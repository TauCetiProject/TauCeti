/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Division
public import TauCeti.Algebra.CrossedProduct.Quadratic
public import TauCeti.Algebra.CrossedProduct.Splitting.Class
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import TauCeti.Data.Nat.Carry

/-!
# Cyclic crossed products and cyclic presentations of division algebras

Let `L/K` be a finite Galois extension whose automorphism group `Aut_K(L)` is cyclic, generated
by `g`, and let `n = orderOf g` (which equals `[L : K]`). For a unit `a ∈ Kˣ`, the **cyclic
`2`-cocycle** `TauCeti.TwoCocycle.cyclic hg a` assigns to `(gⁱ, gʲ)` (for `0 ≤ i, j < n`) the
value `a` when `i + j ≥ n` and `1` otherwise. Its cohomology class in `H²(Gal(L/K), Lˣ)` is the
periodicity class `TauCeti.cyclicClass hg (Additive.ofMul a)`
(`TauCeti.TwoCocycle.cohomologyClass_cyclic`), so every `2`-cocycle of `Gal(L/K)` is cohomologous
to `TauCeti.TwoCocycle.cyclic hg a` for some `a ∈ Kˣ`
(`TauCeti.TwoCocycle.exists_cohomologous_cyclic`).

The crossed product `CrossedProduct (TwoCocycle.cyclic hg a)` is the classical **cyclic algebra**
`(L/K, g, a)`: its generator `u = basis _ g` is a unit satisfying `u · x = g(x) · u` for all
`x ∈ L`, `uⁱ = basis _ (gⁱ)` for `i < n`, and `uⁿ = a` when `1 < n`, with `L`-basis
`1, u, …, uⁿ⁻¹` (`TauCeti.CrossedProduct.cyclicBasis`).

Combining this with the Brauer classification of crossed products yields the algebraic
cyclic-maximal-subfield presentation: if `D` is a finite-dimensional central division algebra over
`K` split by a cyclic Galois extension `L/K` of degree `TauCeti.Algebra.deg K D`, then `D` is
isomorphic as a `K`-algebra to `(L/K, g, a)` for some `a ∈ Kˣ`
(`TauCeti.CrossedProduct.nonempty_algEquiv_cyclic_of_isSplittingField`), and therefore admits a
cyclic maximal subfield embedding `ι : L →ₐ[K] D` together with a unit `u ∈ Dˣ` and `a ∈ Kˣ`
such that `u · ι x = ι (g x) · u`, `u ^ [L : K] = a`, and `D = ⨁_{i < [L : K]} uⁱ · ι(L)`
(`TauCeti.Algebra.IsSplittingField.exists_cyclicPresentation`).

## Main definitions

* `TauCeti.TwoCocycle.cyclic hg a`: the carry `2`-cocycle of `a ∈ Kˣ` with respect to a generator
  `g` of a finite automorphism group `Aut_K(L)`.
* `TauCeti.CrossedProduct.cyclicBasis`: the `L`-basis `1, u, …, uⁿ⁻¹` of the cyclic crossed
  product, where `u = basis _ g`.

## Main results

* `TauCeti.TwoCocycle.cohomologyClass_cyclic`: the cohomology class of `cyclic hg a` is
  `TauCeti.cyclicClass hg (Additive.ofMul a)`.
* `TauCeti.TwoCocycle.exists_cohomologous_cyclic`: every `2`-cocycle of a finite cyclic Galois
  extension is cohomologous to `cyclic hg a` for some `a ∈ Kˣ`.
* `TauCeti.CrossedProduct.pow_basis_cyclic_of_lt`,
  `TauCeti.CrossedProduct.pow_orderOf_basis_cyclic`: the power relations `uⁱ = u_{gⁱ}` (`i < n`)
  and `uⁿ = a` (`1 < n`) in the cyclic crossed product.
* `TauCeti.BrauerGroup.exists_crossedProductClass_cyclic_eq_of_isSplittingField`: every central
  simple algebra split by a finite cyclic Galois extension has the Brauer class of a cyclic
  crossed product.
* `TauCeti.CrossedProduct.nonempty_algEquiv_cyclic_of_isSplittingField`: a central division
  algebra split by a cyclic Galois extension of degree `deg K D` is isomorphic to a cyclic crossed
  product.
* `TauCeti.Algebra.IsSplittingField.exists_cyclicPresentation`: cyclic presentation
  `D = ⨁_{i < [L : K]} uⁱ · ι(L)` with `u · ι x = ι (g x) · u` and `u ^ [L : K] = a`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§2.5, 4.4,
  4.7.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

open groupCohomology

namespace TauCeti

section Cocycle

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L] [Finite (L ≃ₐ[K] L)]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

namespace TwoCocycle

/-- **The cyclic carry cocycle** of `a ∈ Kˣ` with respect to a generator `g` of a finite
automorphism group `Aut_K(L)`: on `(gⁱ, gʲ)` with `0 ≤ i, j < orderOf g`, it takes the value `a`
if `i + j ≥ orderOf g` and `1` otherwise. -/
def cyclic (a : Kˣ) : TwoCocycle K L where
  toFun σ τ :=
    Units.map (algebraMap K L : K →* L) a ^
      if orderOf g ≤ cyclicLog g hg σ + cyclicLog g hg τ then 1 else 0
  isMulCocycle₂ σ τ ρ := by
    set u : Lˣ := Units.map (algebraMap K L : K →* L) a
    have hu : ∀ x : L ≃ₐ[K] L, x • u = u := fun x ↦ Units.ext (AlgEquiv.commutes x a)
    have hcarry := Nat.carry_add_carry (cyclicLog_lt g hg σ) (cyclicLog_lt g hg τ)
      (cyclicLog_lt g hg ρ)
    dsimp only
    rw [← pow_add, smul_pow', hu, ← pow_add, cyclicLog_mul, cyclicLog_mul, hcarry]

/-- Evaluation of `TwoCocycle.cyclic` in terms of `TauCeti.cyclicLog`. -/
@[simp low]
theorem cyclic_toFun_apply (a : Kˣ) (σ τ : L ≃ₐ[K] L) :
    (cyclic hg a).toFun σ τ =
      if orderOf g ≤ cyclicLog g hg σ + cyclicLog g hg τ then
        Units.map (algebraMap K L : K →* L) a
      else 1 := by
  dsimp [cyclic]
  split_ifs <;> simp

/-- On powers `(gⁱ, gʲ)` with `i, j < orderOf g`, the cyclic cocycle of `a` is `a` if
`i + j ≥ orderOf g` and `1` otherwise. -/
@[simp]
theorem cyclic_toFun_pow (a : Kˣ) {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g) :
    (cyclic hg a).toFun (g ^ i) (g ^ j) =
      if orderOf g ≤ i + j then Units.map (algebraMap K L : K →* L) a else 1 := by
  simp [cyclic_toFun_apply, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- The cyclic cocycle is `1` when its second argument is `1`; with
`TauCeti.TwoCocycle.toFun_one_left`, it is also `1` when its first argument is `1`. -/
@[simp]
theorem cyclic_toFun_one_right (a : Kˣ) (σ : L ≃ₐ[K] L) :
    (cyclic hg a).toFun σ 1 = 1 := by
  have hlt : cyclicLog g hg σ < orderOf g := cyclicLog_lt g hg σ
  have hlog : cyclicLog g hg (1 : L ≃ₐ[K] L) = 0 := by
    simpa using cyclicLog_pow g hg 0
  simp [cyclic_toFun_apply, hlog, hlt.not_ge]

/-- The cyclic cocycle of `1` is trivial. -/
@[simp]
theorem cyclic_one : cyclic hg (1 : Kˣ) = 1 := by
  ext σ τ
  simp [cyclic]

/-- The cyclic cocycle is multiplicative in `a`. -/
@[simp]
theorem cyclic_mul (a b : Kˣ) : cyclic hg (a * b) = cyclic hg a * cyclic hg b := by
  ext σ τ
  simp only [TwoCocycle.toFun_mul, cyclic_toFun_apply]
  split_ifs <;> simp

/-- The cyclic cocycle commutes with inversion in `a`. -/
@[simp]
theorem cyclic_inv (a : Kˣ) : cyclic hg a⁻¹ = (cyclic hg a)⁻¹ := by
  ext σ τ
  simp only [TwoCocycle.toFun_inv, cyclic_toFun_apply]
  split_ifs <;> simp

/-- The cyclic cocycle commutes with division in `a`. -/
@[simp]
theorem cyclic_div (a b : Kˣ) : cyclic hg (a / b) = cyclic hg a / cyclic hg b := by
  ext σ τ
  simp only [TwoCocycle.toFun_div, cyclic_toFun_apply]
  split_ifs <;> simp

/-- In order two, the cyclic cocycle agrees with `TwoCocycle.quadratic`. -/
theorem cyclic_eq_quadratic (h : Nat.card (L ≃ₐ[K] L) = 2) (a : Kˣ) :
    cyclic hg a = quadratic h a := by
  have hord : orderOf g = 2 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans h
  ext σ τ
  rcases eq_or_ne σ 1 with rfl | hσ
  · simp
  rcases eq_or_ne τ 1 with rfl | hτ
  · simp
  have hσ_log : cyclicLog g hg σ = 1 := by
    have hlt : cyclicLog g hg σ < 2 := hord ▸ cyclicLog_lt g hg σ
    have hne : cyclicLog g hg σ ≠ 0 := by
      intro h0
      apply hσ
      rw [← pow_cyclicLog g hg σ, h0, pow_zero]
    omega
  have hτ_lt : cyclicLog g hg τ < 2 := hord ▸ cyclicLog_lt g hg τ
  have hτ_ne : cyclicLog g hg τ ≠ 0 := by
    intro h0
    apply hτ
    rw [← pow_cyclicLog g hg τ, h0, pow_zero]
  have hτ_log : cyclicLog g hg τ = 1 := by omega
  simp [cyclic_toFun_apply, hord, hσ_log, hτ_log,
    quadratic_toFun_of_ne_one_of_ne_one h a hσ hτ]

end TwoCocycle

end Cocycle

namespace CrossedProduct

section CyclicAlgebra

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L] [Finite (L ≃ₐ[K] L)]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- The canonical isomorphism `(L ≃ₐ[K] L) ≃ Fin (orderOf g)` sending `gⁱ` to `i`. -/
private noncomputable def autEquivFin : (L ≃ₐ[K] L) ≃ Fin (orderOf g) where
  toFun σ := ⟨cyclicLog g hg σ, cyclicLog_lt g hg σ⟩
  invFun i := g ^ (i : ℕ)
  left_inv σ := pow_cyclicLog g hg σ
  right_inv i := Fin.ext (by simp [cyclicLog_pow, Nat.mod_eq_of_lt i.isLt])

/-- In the cyclic crossed product `CrossedProduct (TwoCocycle.cyclic hg a)`, the generator
`u = basis _ g` is a unit. -/
theorem isUnit_basis_cyclic (a : Kˣ) : IsUnit (basis (TwoCocycle.cyclic hg a) g) := by
  let c := TwoCocycle.cyclic hg a
  let r : CrossedProduct c := basis c g⁻¹ * inc c (((c.toFun g g⁻¹)⁻¹ : Lˣ) : L)
  let l : CrossedProduct c := inc c (((c.toFun g⁻¹ g)⁻¹ : Lˣ) : L) * basis c g⁻¹
  have hr : basis c g * r = 1 := by
    dsimp [r]
    rw [← mul_assoc, basis_mul_basis, mul_inv_cancel, basis_one, TwoCocycle.cyclic_toFun_one_right,
      Units.val_one, map_one, mul_one, ← map_mul, Units.mul_inv, map_one]
  have hl : l * basis c g = 1 := by
    dsimp [l]
    rw [mul_assoc, basis_mul_basis, inv_mul_cancel, basis_one, TwoCocycle.cyclic_toFun_one_right,
      Units.val_one, map_one, mul_one, ← map_mul, Units.inv_mul, map_one]
  have hlr : l = r := by
    calc
      l = l * (basis c g * r) := by rw [hr, mul_one]
      _ = (l * basis c g) * r := (mul_assoc l (basis c g) r).symm
      _ = r := by rw [hl, one_mul]
  exact ⟨⟨basis c g, r, hr, hlr ▸ hl⟩, rfl⟩

/-- The powers of the cyclic generator `u = basis _ g` below `orderOf g` are the basis elements
`basis _ (g ^ i)`. -/
@[simp]
theorem pow_basis_cyclic_of_lt (a : Kˣ) {i : ℕ} (hi : i < orderOf g) :
    basis (TwoCocycle.cyclic hg a) g ^ i = basis (TwoCocycle.cyclic hg a) (g ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero, one_def, TwoCocycle.cyclic_toFun_one_right, inv_one, Units.val_one,
      one_smul]
  | succ i ih =>
    have hi_lt : i < orderOf g := Nat.lt_of_succ_lt hi
    have h1_lt : 1 < orderOf g := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le i)) hi
    have hc : (TwoCocycle.cyclic hg a).toFun (g ^ i) g = 1 := by
      have h := TwoCocycle.cyclic_toFun_pow hg a hi_lt h1_lt
      rwa [pow_one, ite_eq_right (fun hle ↦ absurd hle (by omega))] at h
    rw [pow_succ, ih hi_lt, basis_mul_basis, hc, Units.val_one, map_one, one_mul, pow_succ]

/-- When `1 < orderOf g`, raising the cyclic generator `u = basis _ g` to `orderOf g` yields the
twisting parameter `a ∈ Kˣ` inside `CrossedProduct (TwoCocycle.cyclic hg a)`. -/
theorem pow_orderOf_basis_cyclic (hg1 : 1 < orderOf g) (a : Kˣ) :
    basis (TwoCocycle.cyclic hg a) g ^ orderOf g =
      algebraMap K (CrossedProduct (TwoCocycle.cyclic hg a)) (a : K) := by
  let c := TwoCocycle.cyclic hg a
  have hsub : orderOf g - 1 < orderOf g := Nat.sub_lt (lt_trans Nat.zero_lt_one hg1) Nat.zero_lt_one
  have hc : c.toFun (g ^ (orderOf g - 1)) g = Units.map (algebraMap K L : K →* L) a := by
    have h := TwoCocycle.cyclic_toFun_pow hg a hsub hg1
    rw [pow_one] at h
    rw [h]
    split_ifs <;> [rfl; omega]
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (le_of_lt hg1), pow_orderOf_eq_one]
  calc
    basis c g ^ orderOf g = basis c g ^ (orderOf g - 1 + 1) := by congr 1; omega
    _ = basis c g ^ (orderOf g - 1) * basis c g := pow_succ _ _
    _ = basis c (g ^ (orderOf g - 1)) * basis c g := by rw [pow_basis_cyclic_of_lt hg a hsub]
    _ = inc c (c.toFun (g ^ (orderOf g - 1)) g : L) * basis c (g ^ (orderOf g - 1) * g) :=
      basis_mul_basis _ _
    _ = inc c (algebraMap K L (a : K)) * basis c 1 := by rw [hc, h1]; rfl
    _ = algebraMap K (CrossedProduct c) (a : K) := by
      rw [basis_one, TwoCocycle.cyclic_toFun_one_right, Units.val_one, map_one, mul_one,
        (inc c).commutes]

/-- **The `L`-basis `1, u, …, uⁿ⁻¹`** of the cyclic crossed product
`CrossedProduct (TwoCocycle.cyclic hg a)`, indexed by `Fin (orderOf g)`. -/
def cyclicBasis (a : Kˣ) :
    Module.Basis (Fin (orderOf g)) L (CrossedProduct (TwoCocycle.cyclic hg a)) :=
  (basis (TwoCocycle.cyclic hg a)).reindex (autEquivFin hg)

/-- The `i`-th vector of `CrossedProduct.cyclicBasis` is `basis _ g ^ (i : ℕ)`. -/
@[simp]
theorem cyclicBasis_apply (a : Kˣ) (i : Fin (orderOf g)) :
    cyclicBasis hg a i = basis (TwoCocycle.cyclic hg a) g ^ (i : ℕ) := by
  dsimp [cyclicBasis, autEquivFin]
  rw [Module.Basis.reindex_apply, Equiv.coe_fn_symm_mk, pow_basis_cyclic_of_lt hg a i.isLt]

/-- The map `(Fin (orderOf g) → L) → CrossedProduct (TwoCocycle.cyclic hg a)` sending `f` to
`∑ i, inc _ (f i) * u ^ i` is bijective. -/
theorem cyclicLeft_bijective (a : Kˣ) :
    Function.Bijective (fun f : Fin (orderOf g) → L ↦
      ∑ i : Fin (orderOf g), inc (TwoCocycle.cyclic hg a) (f i) *
        basis (TwoCocycle.cyclic hg a) g ^ (i : ℕ)) := by
  have heq : (fun f : Fin (orderOf g) → L ↦
      ∑ i : Fin (orderOf g), inc (TwoCocycle.cyclic hg a) (f i) *
        basis (TwoCocycle.cyclic hg a) g ^ (i : ℕ)) =
      (cyclicBasis hg a).equivFun.symm := by
    funext f
    simp [Module.Basis.equivFun_symm_apply, smul_def]
  rw [heq]
  exact (cyclicBasis hg a).equivFun.symm.bijective

/-- The map `(Fin (orderOf g) → L) → CrossedProduct (TwoCocycle.cyclic hg a)` sending `f` to
`∑ i, u ^ i * inc _ (f i)` is bijective. -/
theorem cyclicRight_bijective (a : Kˣ) :
    Function.Bijective (fun f : Fin (orderOf g) → L ↦
      ∑ i : Fin (orderOf g), basis (TwoCocycle.cyclic hg a) g ^ (i : ℕ) *
        inc (TwoCocycle.cyclic hg a) (f i)) := by
  let twist : (Fin (orderOf g) → L) → (Fin (orderOf g) → L) := fun f i ↦ (g ^ (i : ℕ)) (f i)
  have htwist : Function.Bijective twist := by
    refine ⟨fun f₁ f₂ h ↦ funext fun i ↦ (g ^ (i : ℕ)).injective (congrFun h i),
      fun f ↦ ⟨fun i ↦ (g ^ (i : ℕ)).symm (f i),
        funext fun i ↦ (g ^ (i : ℕ)).apply_symm_apply (f i)⟩⟩
  have hcomp : (fun f : Fin (orderOf g) → L ↦
      ∑ i : Fin (orderOf g), basis (TwoCocycle.cyclic hg a) g ^ (i : ℕ) *
        inc (TwoCocycle.cyclic hg a) (f i)) =
      (fun f : Fin (orderOf g) → L ↦
        ∑ i : Fin (orderOf g), inc (TwoCocycle.cyclic hg a) (f i) *
          basis (TwoCocycle.cyclic hg a) g ^ (i : ℕ)) ∘ twist := by
    funext f
    simp only [Function.comp_apply, twist]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_basis_cyclic_of_lt hg a i.isLt, basis_mul_inc]
  rw [hcomp]
  exact (cyclicLeft_bijective hg a).comp htwist

end CyclicAlgebra

end CrossedProduct

section CohomologyAndSplitting

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

namespace TwoCocycle

/-- **The cyclic cocycle is the carry cocycle.** Its cohomology class in `H²(Aut_K(L), Lˣ)` is
`TauCeti.cyclicClass hg (Additive.ofMul a)`. -/
theorem cohomologyClass_cyclic (a : Kˣ) :
    (cyclic hg a).cohomologyClass = cyclicClass hg (Additive.ofMul a) := by
  rw [cohomologyClass_def]
  exact H2π_eq_cyclicClass hg _ a fun i j hi hj ↦ by
    rw [coe_toCocycles₂]
    -- `Rep.toAdditive.symm` on `Additive Lˣ` is definitionally the identity, so `split_ifs`
    -- exposes `Additive.toMul (Additive.ofMul _) = _` and `Additive.toMul 0 = 1`.
    simpa [cyclic_toFun_pow hg a hi hj] using by split_ifs <;> rfl

variable [IsGalois K L]

/-- The cohomology class of `TwoCocycle.cyclic hg a` vanishes exactly when `a` is a norm from
`L`. -/
@[simp]
theorem cohomologyClass_cyclic_eq_zero_iff (a : Kˣ) :
    (cyclic hg a).cohomologyClass = 0 ↔ a ∈ normGroup K L := by
  rw [cohomologyClass_cyclic, cyclicClass_eq_zero_iff]

/-- The cohomology classes of `TwoCocycle.cyclic hg a` and `TwoCocycle.cyclic hg b` agree
exactly when `a / b` is a norm from `L`. -/
@[simp]
theorem cohomologyClass_cyclic_eq_iff (a b : Kˣ) :
    (cyclic hg a).cohomologyClass = (cyclic hg b).cohomologyClass ↔ a / b ∈ normGroup K L := by
  rw [cohomologyClass_cyclic, cohomologyClass_cyclic, cyclicClass_eq_iff]

/-- Two cyclic cocycles `cyclic hg a` and `cyclic hg b` are cohomologous exactly when `a / b` is a
norm from `L`. -/
theorem cohomologous_cyclic_iff (a b : Kˣ) :
    (cyclic hg a).Cohomologous (cyclic hg b) ↔ a / b ∈ normGroup K L := by
  simp

/-- **Every `2`-cocycle of a finite cyclic Galois extension is cohomologous to a cyclic cocycle.**
-/
theorem exists_cohomologous_cyclic (z : TwoCocycle K L) :
    ∃ a : Kˣ, z.Cohomologous (cyclic hg a) := by
  obtain ⟨a, ha⟩ := cyclicClass_surjective hg z.cohomologyClass
  exact ⟨a.toMul, by
    rw [cohomologous_iff_cohomologyClass_eq, cohomologyClass_cyclic, ofMul_toMul, ha]⟩

end TwoCocycle

namespace BrauerGroup

variable [IsGalois K L]

/-- **Every central simple algebra split by a finite cyclic Galois extension has the Brauer class
of a cyclic crossed product.** -/
theorem exists_crossedProductClass_cyclic_eq_of_isSplittingField {A : Type} [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hsplit : Algebra.IsSplittingField K A L) :
    ∃ a : Kˣ, crossedProductClass (TwoCocycle.cyclic hg a) = mk (CSA.of K A) := by
  obtain ⟨c, hc⟩ := exists_crossedProductClass_eq_of_isSplittingField hsplit
  obtain ⟨a, ha⟩ := TwoCocycle.exists_cohomologous_cyclic hg c
  exact ⟨a, (crossedProductClass_eq_of_cohomologous ha).symm.trans hc⟩

end BrauerGroup

namespace CrossedProduct

variable [IsGalois K L]

/-- **A central division algebra split by a cyclic Galois extension of degree `deg K D` is a
cyclic crossed product.** -/
theorem nonempty_algEquiv_cyclic_of_isSplittingField {D : Type} [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hsplit : Algebra.IsSplittingField K D L) (hdeg : Module.finrank K L = Algebra.deg K D) :
    ∃ a : Kˣ, Nonempty (CrossedProduct (TwoCocycle.cyclic hg a) ≃ₐ[K] D) := by
  obtain ⟨a, ha⟩ := BrauerGroup.exists_crossedProductClass_cyclic_eq_of_isSplittingField hg hsplit
  let C := CrossedProduct (TwoCocycle.cyclic hg a)
  obtain ⟨m, hm, E, hE, hEalg, hEcentral, hEfinite, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K C
  let _ : DivisionRing E := hE
  let _ : Algebra K E := hEalg
  let _ : Algebra.IsCentral K E := hEcentral
  let _ : FiniteDimensional K E := hEfinite
  have hbrauer : BrauerGroup.mk (CSA.of K E) = BrauerGroup.mk (CSA.of K D) := by
    have hE' : BrauerGroup.mk (CSA.of K C) = BrauerGroup.mk (CSA.of K E) := by
      calc
        BrauerGroup.mk (CSA.of K C) = BrauerGroup.mk (CSA.matrix (CSA.of K E) m) :=
          BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of K C)
            (B := CSA.matrix (CSA.of K E) m) e
        _ = BrauerGroup.mk (CSA.of K E) := BrauerGroup.mk_matrix (K := K) (CSA.of K E) m
    rw [BrauerGroup.crossedProductClass_def] at ha
    rw [← hE', ha]
  obtain ⟨eED⟩ := BrauerGroup.nonempty_algEquiv_of_mk_eq_mk hbrauer
  have hfin : m ^ 2 * Module.finrank K D = Module.finrank K D := by
    have hCE : Module.finrank K C = m ^ 2 * Module.finrank K E := by
      simpa [sq] using
        (e.toLinearEquiv.finrank_eq.trans (Module.finrank_matrix (Fin m) (Fin m) (R := K) (M := E)))
    calc
      m ^ 2 * Module.finrank K D = m ^ 2 * Module.finrank K E := by
        rw [eED.toLinearEquiv.finrank_eq]
      _ = Module.finrank K C := hCE.symm
      _ = Module.finrank K L ^ 2 := finrank_eq_finrank_sq _
      _ = Algebra.deg K D ^ 2 := by rw [hdeg]
      _ = Module.finrank K D := Algebra.deg_sq K D
  have hm1 : m = 1 := by
    have hm2 : m ^ 2 = 1 :=
      Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := D))
        (hfin.trans (one_mul _).symm)
    nlinarith
  subst hm1
  let e1 : Matrix (Fin 1) (Fin 1) E ≃ₐ[K] E :=
    { toFun := fun M ↦ M 0 0
      invFun := fun x _ _ ↦ x
      left_inv := fun M ↦ by
        ext i j
        fin_cases i
        fin_cases j
        rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun M N ↦ by simp [Matrix.mul_apply]
      map_add' := fun M N ↦ rfl
      commutes' := fun r ↦ rfl }
  exact ⟨a, ⟨e.trans (e1.trans eED)⟩⟩

end CrossedProduct

namespace Algebra.IsSplittingField

private noncomputable def algEquivOfFinrankEqOne {A : Type} [Ring A] [Nontrivial A] [Algebra K A]
    [Module.Finite K A] (hfin : Module.finrank K A = 1) : K ≃ₐ[K] A :=
  have hinj : Function.Injective (Algebra.ofId K A) := (Algebra.ofId K A).toRingHom.injective
  have hdim : Module.finrank K K = Module.finrank K A := by rw [Module.finrank_self, hfin]
  AlgEquiv.ofBijective (Algebra.ofId K A)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (Algebra.ofId K A).toLinearMap)).1 hinj⟩

private theorem exists_cyclicPresentation_of_finrank_eq_one {D : Type} [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D]
    (hfinL : Module.finrank K L = 1) (hfinD : Module.finrank K D = 1) (hg1 : g = 1) :
    ∃ (ι : L →ₐ[K] D) (u : Dˣ) (a : Kˣ),
      (∀ x : L, (u : D) * ι x = ι (g x) * u) ∧
      (u : D) ^ Module.finrank K L = algebraMap K D (a : K) ∧
      Function.Bijective (fun f : Fin (Module.finrank K L) → L ↦
        ∑ i : Fin (Module.finrank K L), (u : D) ^ (i : ℕ) * ι (f i)) := by
  have eKL : K ≃ₐ[K] L := algEquivOfFinrankEqOne hfinL
  have eKD : K ≃ₐ[K] D := algEquivOfFinrankEqOne hfinD
  let ι : L →ₐ[K] D := eKD.toAlgHom.comp eKL.symm.toAlgHom
  refine ⟨ι, 1, 1, fun x ↦ by simp [hg1], by simp, ?_⟩
  have h1 : (fun f : Fin (Module.finrank K L) → L ↦
      ∑ i : Fin (Module.finrank K L), ((1 : Dˣ) : D) ^ (i : ℕ) * ι (f i)) =
      fun f ↦ ι (f (Fin.cast hfinL.symm 0)) := by
    funext f
    rw [Finset.sum_eq_single (Fin.cast hfinL.symm 0)]
    · simp
    · intro i _ hi
      exact absurd (Fin.ext (by have := i.isLt; omega)) hi
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h1]
  have hιbij : Function.Bijective ι := eKD.bijective.comp eKL.symm.bijective
  refine ⟨fun f₁ f₂ h ↦ funext fun i ↦ ?_, fun y ↦ ⟨fun _ ↦ eKL (eKD.symm y), by simp [ι]⟩⟩
  rw [show i = Fin.cast hfinL.symm 0 from Fin.ext (by have := i.isLt; omega)]
  exact hιbij.1 h

variable [IsGalois K L]

include hg in
/-- **Cyclic maximal subfield and cyclic presentation of a central division algebra.** Let `D` be
a finite-dimensional central division algebra over `K`, split by a finite cyclic Galois extension
`L/K` of degree `deg K D` with generator `g`. Then `D` admits a `K`-algebra embedding
`ι : L →ₐ[K] D` (hence a maximal subfield of degree `deg K D`), a unit `u : Dˣ`, and a nonzero
twisting parameter `a : Kˣ` such that `u * ι x = ι (g x) * u`, `u ^ [L : K] = a`, and
`f ↦ ∑ i, uⁱ * ι (f i)` is a bijection `(Fin [L : K] → L) → D`. -/
theorem exists_cyclicPresentation {D : Type} [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hsplit : IsSplittingField K D L) (hdeg : Module.finrank K L = deg K D) :
    ∃ (ι : L →ₐ[K] D) (u : Dˣ) (a : Kˣ),
      (∀ x : L, (u : D) * ι x = ι (g x) * u) ∧
      (u : D) ^ Module.finrank K L = algebraMap K D (a : K) ∧
      Function.Bijective (fun f : Fin (Module.finrank K L) → L ↦
        ∑ i : Fin (Module.finrank K L), (u : D) ^ (i : ℕ) * ι (f i)) := by
  have hord : orderOf g = Module.finrank K L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, IsGalois.card_aut_eq_finrank]
  rcases Nat.lt_trichotomy 1 (orderOf g) with hgt | heq1 | hlt
  · obtain ⟨a, ⟨e⟩⟩ := CrossedProduct.nonempty_algEquiv_cyclic_of_isSplittingField hg hsplit hdeg
    let c := TwoCocycle.cyclic hg a
    let u₀ : (CrossedProduct c)ˣ := (CrossedProduct.isUnit_basis_cyclic hg a).unit
    let u : Dˣ := Units.map (e : CrossedProduct c →* D) u₀
    have hu : (u : D) = e (CrossedProduct.basis c g) := by
      dsimp only [u, u₀]
      rw [Units.coe_map, MonoidHom.coe_ofClass]
      exact congrArg e (CrossedProduct.isUnit_basis_cyclic hg a).unit_spec
    refine ⟨e.toAlgHom.comp (CrossedProduct.inc c), u, a, ?_, ?_, ?_⟩
    · intro x
      rw [hu, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_mul, CrossedProduct.basis_mul_inc,
        map_mul, ← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply]
    · rw [hu, ← map_pow, ← hord, CrossedProduct.pow_orderOf_basis_cyclic hg hgt a,
        AlgEquiv.commutes]
    · have hbij := CrossedProduct.cyclicRight_bijective hg a
      have heq : (fun f : Fin (Module.finrank K L) → L ↦
          ∑ i : Fin (Module.finrank K L),
            (u : D) ^ (i : ℕ) * (e.toAlgHom.comp (CrossedProduct.inc c)) (f i)) =
          e ∘ (fun f : Fin (orderOf g) → L ↦
            ∑ i : Fin (orderOf g),
              CrossedProduct.basis c g ^ (i : ℕ) * CrossedProduct.inc c (f i)) ∘
            (fun f i ↦ f (Fin.cast hord i)) := by
        funext f
        simp only [Function.comp_apply, map_sum, map_mul, map_pow, hu, AlgHom.comp_apply,
          AlgEquiv.coe_toAlgHom]
        refine Finset.sum_equiv (Fin.castOrderIso hord.symm).toEquiv (fun _ ↦ by simp) fun i _ ↦ ?_
        simp
      rw [heq]
      refine e.bijective.comp (hbij.comp ?_)
      exact ⟨fun f₁ f₂ h ↦ funext fun i ↦ by simpa using congrFun h (Fin.cast hord.symm i),
        fun f ↦ ⟨fun i ↦ f (Fin.cast hord.symm i), funext fun i ↦ by simp⟩⟩
  · have hfinL : Module.finrank K L = 1 := by rw [← hord, ← heq1]
    have hfinD : Module.finrank K D = 1 := by
      rw [← deg_sq K D, ← hdeg, hfinL, one_pow]
    exact exists_cyclicPresentation_of_finrank_eq_one hfinL hfinD (orderOf_eq_one_iff.1 heq1.symm)
  · exact absurd hlt (not_lt_of_ge (orderOf_pos g))

end Algebra.IsSplittingField

end CohomologyAndSplitting

end TauCeti
