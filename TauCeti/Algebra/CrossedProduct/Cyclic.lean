/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cohomology
public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import TauCeti.Algebra.Group.Pow
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CarryCocycle

/-!
# Cyclic cocycles and the powers of `u_g`

Let `L` be a commutative `K`-algebra and `g` an automorphism of `L/K`. A `2`-cocycle `c` of
`Aut_K(L)` with values in `Lˣ` has the **carry values** of `b ∈ Kˣ` at `g` below `d` if

`c(gⁱ, gʲ) = b` if `i + j ≥ d`, and `1` otherwise, for `0 ≤ i, j < d`.

In the crossed product of such a cocycle, `u_1 = 1` when `d > 0`, the powers of `u_g` below `d`
are the basis elements `u_{gᵏ}`, and `u_g ^ d = b` when `d > 1` and `g ^ d = 1`. When `g` has
order `d > 1` and generates `Aut_K(L)`, the crossed product is therefore generated over `L` by
`u_g`, with `u_g ^ d = b` and `u_g x = g(x) u_g`: classically, it is the cyclic algebra
`(L/K, g, b)`.

For a generator `g` of `Aut_K(L)`, the **cyclic cocycle** `TauCeti.TwoCocycle.cyclic hg b` has the
carry values of `b` at `g` below `orderOf g` (`TauCeti.TwoCocycle.cyclic_toFun_pow`). It is `b`
raised to the carry `TauCeti.ContCohomology.characterCarry χ` of the character `χ` of `Aut_K(L)`
sending `g` to `1 / orderOf g`, so its cocycle identity is that of the carry
(`TauCeti.ContCohomology.characterCarry_mul_add`). For `K L : Type` and `L/K` a finite field
extension, its class in `H²(Gal(L/K), Lˣ)` is the class `TauCeti.cyclicClass` of `b` at `g`
(`TauCeti.TwoCocycle.cohomologyClass_cyclic`).

Conversely, let `L/K` be a cyclic Galois extension of fields, in any universes. In the crossed
product of any cocycle, `u_g ^ orderOf g` commutes with `u_g` and lies in `L`, so it is some
`b ∈ Kˣ`, and the cocycle is cohomologous to the cyclic cocycle of `b`
(`TauCeti.TwoCocycle.exists_cohomologous_cyclic`).

## Main definitions

* `TauCeti.TwoCocycle.cyclic hg`: the cyclic cocycle of `b ∈ Kˣ` at a generator `g` of
  `Aut_K(L)`, as a homomorphism `Kˣ →* TwoCocycle K L`.

## Main results

* `TauCeti.TwoCocycle.cyclic_toFun_pow`: the cyclic cocycle of `b` has the carry values of `b` at
  `g` below `orderOf g`.
* `TauCeti.TwoCocycle.cyclic_toFun_autCongr`: an isomorphism `L ≃ₐ[K] M` carries cyclic cocycles to
  cyclic cocycles.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic`: its class is the cyclic class of `b` at `g`.
* `TauCeti.CrossedProduct.basis_one_eq_one_of_carry`, `TauCeti.CrossedProduct.basis_pow_of_lt`,
  `TauCeti.CrossedProduct.basis_pow_eq_algebraMap`: for a cocycle with the carry values of `b` at
  `g` below `d`, `u_1 = 1` when `0 < d`, `u_g ^ k = u_{gᵏ}` for `k < d`, and `u_g ^ d = b` when
  `1 < d` and `g ^ d = 1`.
* `TauCeti.CrossedProduct.exists_cyclic_generator`: if `g` generates `Aut_K(L)` and has finite
  order, the crossed product of the cyclic cocycle of `a` has a unit `u` with `u x = g(x) u`,
  `u ^ orderOf g = a` and `u ^ i = u_{gⁱ}` for `i < orderOf g`, also when `g = 1`.
* `TauCeti.CrossedProduct.exists_powBasis_apply_eq_pow`: if `g` generates `Aut_K(L)` and has finite
  order `d`, and `u ^ i = u_{gⁱ}` for all `i < d`, then `1, u, …, u ^ (d - 1)` is an `L`-basis.
* `TauCeti.TwoCocycle.cohomologous_cyclic_of_basis_pow_eq`: a cocycle with
  `u_g ^ orderOf g = b` is cohomologous to the cyclic cocycle of `b`.
* `TauCeti.TwoCocycle.exists_cohomologous_cyclic`: every cocycle of a finite cyclic Galois
  extension is cohomologous to a cyclic cocycle.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §2.5 and §4.7.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

section Cocycle

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L]

namespace TwoCocycle

variable {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **The cyclic cocycle** of `b ∈ Kˣ` at a generator `g` of `Aut_K(L)`: `b` raised to the carry of
the character of `Aut_K(L)` sending `g` to `1 / orderOf g`. At `(gⁱ, gʲ)` with
`0 ≤ i, j < orderOf g`, it is `b` if `i + j ≥ orderOf g` and `1` otherwise (`cyclic_toFun_pow`).
It is multiplicative in `b`, a homomorphism `Kˣ →* TwoCocycle K L`. -/
def cyclic : Kˣ →* TwoCocycle K L where
  toFun b :=
    { toFun σ τ := Units.map (algebraMap K L : K →* L) b ^ characterCarry
        (MonoidHom.toAdditiveLeft (monoidHomOfForallMemZpowers hg
          (g' := .ofAdd ((1 / orderOf g : ℚ) : AddCircle (1 : ℚ))) (by
            -- the class of `1 / orderOf g` has order `orderOf g`, or is `0` if `orderOf g = 0`
            rcases (orderOf g).eq_zero_or_pos with h | h
            · simp [h]
            · rw [orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div h]))) σ τ
      isMulCocycle₂ σ τ ρ := by
        -- `b` is fixed by `Aut_K(L)`, and the carry is an integer `2`-cocycle
        have hb (σ : L ≃ₐ[K] L) : σ • Units.map (algebraMap K L : K →* L) b =
            Units.map (algebraMap K L : K →* L) b :=
          Units.ext (AlgEquiv.commutes σ b)
        simp only [smul_zpow', hb, ← zpow_add, characterCarry_mul_add] }
  map_one' := TwoCocycle.ext <| funext₂ fun σ τ ↦ by simp
  map_mul' a b := TwoCocycle.ext <| funext₂ fun σ τ ↦ by simp [mul_zpow]

/-- **The values of the cyclic cocycle**: for `0 ≤ i, j < orderOf g`, the cyclic cocycle of `b` at
`(gⁱ, gʲ)` is `b` if `i + j ≥ orderOf g` and `1` otherwise. -/
@[simp]
theorem cyclic_toFun_pow (b : Kˣ) {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g) :
    (cyclic hg b).toFun (g ^ i) (g ^ j) =
      if orderOf g ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1 := by
  simp only [cyclic, MonoidHom.coe_mk, OneHom.coe_mk]
  -- the character sends `gᵏ` to `k / orderOf g`
  rw [characterCarry_eq_ite _ hi hj ?_ ?_]
  · split_ifs <;> simp
  all_goals simp [div_eq_mul_inv]

/-- An isomorphism `e : L ≃ₐ[K] M` carries the cyclic cocycle of `b` at `g` to the cyclic cocycle
of `b` at the generator `e g e⁻¹` of `Aut_K(M)`. -/
theorem cyclic_toFun_autCongr {M : Type*} [CommRing M] [Algebra K M] (e : L ≃ₐ[K] M) (b : Kˣ)
    (σ τ : L ≃ₐ[K] L) :
    (cyclic ((Subgroup.eq_top_iff' _).1 (Subgroup.zpowers_apply_eq_top_of_surjective
        e.autCongr.surjective ((Subgroup.eq_top_iff' _).2 hg))) b).toFun
        (e.autCongr σ) (e.autCongr τ) =
      Units.map e.toMonoidHom ((cyclic hg b).toFun σ τ) := by
  -- characters with the same value at `g` and at `e g e⁻¹` correspond, so their carries agree
  have hcarry (χ : Additive (L ≃ₐ[K] L) →+ AddCircle (1 : ℚ))
      (ψ : Additive (M ≃ₐ[K] M) →+ AddCircle (1 : ℚ))
      (h : ψ (.ofMul (e.autCongr g)) = χ (.ofMul g)) :
      characterCarry ψ (e.autCongr σ) (e.autCongr τ) = characterCarry χ σ τ := by
    have hχ : ψ.comp e.autCongr.toMonoidHom.toAdditive = χ :=
      (AddMonoidHom.eq_iff_eq_on_generator (g := Additive.ofMul g) (fun ρ ↦ hg ρ.toMul) _ _).2 h
    rw [← hχ]
    exact (characterCarry_comp ψ e.autCongr.toMonoidHom σ τ).symm
  simp only [cyclic, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_zpow]
  refine congrArg₂ (· ^ ·) (Units.ext ?_) (hcarry _ _ ?_)
  · simp
  · simp [-AlgEquiv.autCongr_apply]

end TwoCocycle

namespace CrossedProduct

variable {c : TwoCocycle K L} {g : L ≃ₐ[K] L} {d : ℕ} {b : Kˣ}
  (hc : ∀ i j, i < d → j < d → c.toFun (g ^ i) (g ^ j) =
    if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
include hc

/-- A cocycle with the carry values of `b` at `g` below `d > 0` is normalized, `c(1, 1) = 1`: this
is its value at `(g ^ 0, g ^ 0)`. So `u_1 = 1`. -/
theorem basis_one_eq_one_of_carry (hd : 0 < d) : basis c 1 = 1 := by
  have h : c.toFun 1 1 = 1 := by simpa [hd.ne'] using hc 0 0 hd hd
  rw [basis_one, h, Units.val_one, map_one]

/-- For a cocycle with the carry values of `b` at `g` below `d`, the powers of `u_g` below `d` are
the basis elements `u_{g ^ k}`. -/
theorem basis_pow_of_lt {k : ℕ} (hk : k < d) : basis c g ^ k = basis c (g ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, basis_one_eq_one_of_carry hc hk]
  | succ k ih =>
    -- `k + 1 < d` does not carry, so `c(gᵏ, g) = 1`
    have h : c.toFun (g ^ k) g = 1 := by
      simpa [show ¬d ≤ k + 1 by omega] using hc k 1 (by omega) (by omega)
    rw [pow_succ, ih (by omega), basis_mul_basis, h, ← pow_succ]
    simp

/-- For a cocycle with the carry values of `b` at `g` below `d > 1`, where `g ^ d = 1`, the
`d`-th power of `u_g` is `b`. -/
theorem basis_pow_eq_algebraMap (hd : 1 < d) (hgd : g ^ d = 1) :
    basis c g ^ d = algebraMap K (CrossedProduct c) b := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  -- `k + 1 = d` carries, so `c(gᵏ, g) = b`
  have h : c.toFun (g ^ k) g = Units.map (algebraMap K L : K →* L) b := by
    simpa using hc k 1 (by omega) (by omega)
  rw [pow_succ, basis_pow_of_lt hc k.lt_succ_self, basis_mul_basis, h, ← pow_succ, hgd,
    basis_one_eq_one_of_carry hc (by omega), mul_one]
  simp

end CrossedProduct

namespace CrossedProduct

variable {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **A generator of the cyclic algebra**: if `g` has finite order, the crossed product of the
cyclic cocycle of `a` at `g` has a unit `u` with `u x = g(x) u` for `x ∈ L` and
`u ^ orderOf g = a`, whose powers below `orderOf g` are the basis elements `u_{g ^ i}`. This
includes the case `g = 1`. -/
theorem exists_cyclic_generator (h : IsOfFinOrder g) (a : Kˣ) :
    ∃ u : (CrossedProduct (TwoCocycle.cyclic hg a))ˣ,
      (∀ x, (u : CrossedProduct (TwoCocycle.cyclic hg a)) * inc (TwoCocycle.cyclic hg a) x =
        inc (TwoCocycle.cyclic hg a) (g x) * (u : CrossedProduct (TwoCocycle.cyclic hg a))) ∧
      (u : CrossedProduct (TwoCocycle.cyclic hg a)) ^ orderOf g = algebraMap K _ (a : K) ∧
      ∀ i < orderOf g, (u : CrossedProduct (TwoCocycle.cyclic hg a)) ^ i = basis _ (g ^ i) := by
  have hc (i j : ℕ) (hi : i < orderOf g) (hj : j < orderOf g) :=
    TwoCocycle.cyclic_toFun_pow hg a hi hj
  obtain h1 | h1 := (Nat.one_le_iff_ne_zero.2 h.orderOf_pos.ne').eq_or_lt
  · have hg1 : g = 1 := orderOf_eq_one_iff.1 h1.symm
    refine ⟨Units.map (algebraMap K (CrossedProduct (TwoCocycle.cyclic hg a)) : K →* _) a,
      fun x ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · have hx : g x = x := by rw [hg1, AlgEquiv.one_apply]
      rw [hx]
      exact Algebra.commutes (a : K) _
    · rw [← h1, pow_one]
      simp
    · obtain rfl : i = 0 := by omega
      rw [pow_zero, pow_zero, basis_one_eq_one_of_carry hc hi]
  · refine ⟨(isUnit_basis _ g).unit, fun x ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · rw [IsUnit.unit_spec, basis_mul_inc]
    · rw [IsUnit.unit_spec, basis_pow_eq_algebraMap hc h1 (pow_orderOf_eq_one g)]
    · rw [IsUnit.unit_spec, basis_pow_of_lt hc hi]

include hg in
/-- **A basis of powers**: if `g` generates `Aut_K(L)` and has order `d ≠ 0`, and the powers of an
element `u` below `d` are the basis elements `u_{g ^ i}`, then `1, u, …, u ^ (d - 1)` is an
`L`-basis of the crossed product. -/
theorem exists_powBasis_apply_eq_pow {c : TwoCocycle K L} {d : ℕ} [NeZero d] (ho : orderOf g = d)
    {u : CrossedProduct c} (hu : ∀ i < d, u ^ i = basis c (g ^ i)) :
    ∃ B : Module.Basis (Fin d) L (CrossedProduct c), ∀ i, B i = u ^ (i : ℕ) :=
  ⟨(basis c).reindex (cyclicPowEquiv g hg ho).symm, fun i ↦ by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, cyclicPowEquiv_apply, hu i i.isLt]⟩

end CrossedProduct

/-- **A cocycle is determined up to coboundary by `u_g ^ orderOf g`**: if `g` generates the finite
group `Aut_K(L)` and `u_g ^ orderOf g = b` in the crossed product of `z`, with `b ∈ Kˣ`, then `z` is
cohomologous to the cyclic cocycle of `b`. -/
theorem TwoCocycle.cohomologous_cyclic_of_basis_pow_eq [Finite (L ≃ₐ[K] L)] {g : L ≃ₐ[K] L}
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) {z : TwoCocycle K L} {b : Kˣ}
    (hb : CrossedProduct.basis z g ^ orderOf g = algebraMap K (CrossedProduct z) b) :
    z.Cohomologous (cyclic hg b) := by
  choose x hx using CrossedProduct.exists_basis_pow_eq_smul_basis z g
  have hcyclic (σ τ : L ≃ₐ[K] L) : (cyclic hg b).toFun σ τ =
      if orderOf g ≤ cyclicLog g hg σ + cyclicLog g hg τ then
        Units.map (algebraMap K L : K →* L) b else 1 := by
    simpa only [pow_cyclicLog] using
      cyclic_toFun_pow hg b (cyclicLog_lt g hg σ) (cyclicLog_lt g hg τ)
  -- the exponents of `σ` and `τ` add up to that of `σ * τ`, up to one factor `u_g ^ orderOf g = b`
  have hadd (σ τ : L ≃ₐ[K] L) :
      CrossedProduct.basis z g ^ (cyclicLog g hg σ + cyclicLog g hg τ) =
        ((cyclic hg b).toFun σ τ : L) • CrossedProduct.basis z g ^ cyclicLog g hg (σ * τ) := by
    have h := pow_mul_mul_pow_mul_eq hb (Nat.one_mul (orderOf g)) (cyclicLog_lt g hg σ)
      (cyclicLog_lt g hg τ)
    simp only [one_mul, ← pow_add] at h
    rw [h, cyclicLog_mul, hcyclic, CrossedProduct.smul_def]
    split_ifs
    · simpa using (Algebra.commutes (b : K) _).symm
    · simp
  refine cohomologous_iff.2 ⟨fun σ ↦ x (cyclicLog g hg σ), fun σ τ ↦ ?_⟩
  -- compare the coefficients of `u_{σ τ}` in `hadd`
  have h := hadd σ τ
  rw [pow_add] at h
  simp only [hx, pow_cyclicLog, CrossedProduct.smul_basis_mul_smul_basis, smul_smul] at h
  replace h := (CrossedProduct.basis z).linearIndependent.smul_left_injective (σ * τ) h
  rw [← Units.mul_inv_cancel_right ((cyclic hg b).toFun σ τ : L) (x (cyclicLog g hg (σ * τ))), ← h]
  ring

end Cocycle

section Galois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {g : L ≃ₐ[K] L}
  (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
include hg

/-- In the crossed product of any cocycle of a Galois extension whose group is generated by `g`,
the power `u_g ^ orderOf g` is an element of `Kˣ`. -/
theorem CrossedProduct.exists_basis_pow_orderOf_eq_algebraMap (z : TwoCocycle K L) :
    ∃ b : Kˣ, basis z g ^ orderOf g = algebraMap K (CrossedProduct z) b := by
  have := IsGalois.finiteDimensional_of_zpowers_eq_top g ((Subgroup.eq_top_iff' _).2 hg)
  obtain ⟨x, hx⟩ := exists_basis_pow_eq_smul_basis z g (orderOf g)
  rw [pow_orderOf_eq_one, basis_one, smul_def, ← map_mul, ← Units.val_mul] at hx
  generalize x * z.toFun 1 1 = y at hx
  have hy : g y = y := by
    refine (inc z).toRingHom.injective ((isUnit_basis z g).mul_right_cancel ?_)
    calc inc z (g y) * basis z g = basis z g * inc z y := (basis_mul_inc g _).symm
      _ = inc z y * basis z g := by rw [← hx, ← pow_succ', pow_succ]
  -- `y` is fixed by the generator `g`, hence by the Galois group
  obtain ⟨b, hb⟩ := exists_unitsMap_eq_of_smul_eq hg (x := y) (Units.ext hy)
  exact ⟨b, by rw [hx, ← hb, Units.coe_map, MonoidHom.coe_ofClass, AlgHom.commutes]⟩

/-- **Every `2`-cocycle of a finite cyclic Galois extension is cohomologous to a cyclic cocycle.**
For `K L : Type` this is the surjectivity `TauCeti.cyclicClass_surjective` of the cyclic class; here
`K` and `L` are in any universes. The extension is finite because one element generates its Galois
group. -/
theorem TwoCocycle.exists_cohomologous_cyclic (z : TwoCocycle K L) :
    ∃ b : Kˣ, z.Cohomologous (cyclic hg b) := by
  have := IsGalois.finiteDimensional_of_zpowers_eq_top g ((Subgroup.eq_top_iff' _).2 hg)
  exact (CrossedProduct.exists_basis_pow_orderOf_eq_algebraMap hg z).imp fun _ hb ↦
    cohomologous_cyclic_of_basis_pow_eq hg hb

end Galois

section Cohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {g : L ≃ₐ[K] L}
  (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

namespace TwoCocycle

/-- **The cyclic cocycle represents the cyclic class**: the class of the cyclic cocycle of `b` in
`H²(Gal(L/K), Lˣ)` is the class `TauCeti.cyclicClass` of `b` at `g`, the image of `b` under
two-periodicity of the cohomology of the cyclic group `Gal(L/K)`. -/
theorem cohomologyClass_cyclic (b : Kˣ) :
    (cyclic hg b).cohomologyClass = cyclicClass hg (Additive.ofMul b) := by
  rw [cohomologyClass_def]
  refine H2π_eq_cyclicClass hg _ b fun i j hi hj ↦ ?_
  rw [coe_toCocycles₂]
  -- the carrier of the representation is `Additive Lˣ` only up to unfolding
  -- `Rep.ofMulDistribMulAction`, so `toMul_ofMul` does not fire; the value is that of the cocycle
  exact cyclic_toFun_pow hg b hi hj

end TwoCocycle

end Cohomology

end TauCeti
