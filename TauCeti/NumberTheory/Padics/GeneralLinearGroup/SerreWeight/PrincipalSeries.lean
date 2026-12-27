/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.SerreWeight.Basic
import TauCeti.FieldTheory.Finite.ChevalleyWarning.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.NumberTheory.ModularForms.BinaryForms
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Serre weights in the mod `ℓ` principal series of `GL₂(𝔽_ℓ)`

Let `ℓ` be a prime and `k` a field of characteristic `ℓ`. The functions `f : 𝔽_ℓ² → k` which are
homogeneous of degree `n`, that is `f (a x) = aⁿ f(x)` for `a ∈ 𝔽_ℓ`, form a representation of
`GL₂(ℤ_ℓ)` through reduction modulo `ℓ`, a matrix acting by `f ↦ f(gᵀ x)` twisted by a power `m` of
the determinant (`TauCeti.homogeneousFunctionsRep`). For `0 < n` these functions vanish at `0` and
are determined by their values on the `ℓ + 1` lines of `𝔽_ℓ²`: this is a model of the
representation of `GL₂(𝔽_ℓ)` induced from a character of a Borel subgroup.

For `0 < n < ℓ` this file proves that it is an extension of two Serre weights:

`0 → Sym^n k² ⊗ det^m → homogeneous functions → Sym^(ℓ-1-n) k² ⊗ det^(m+n) → 0`.

The first map sends a form of degree `n` to its values on `𝔽_ℓ²`. The second pairs a function with
the `(ℓ - 1 - n)`-th powers of linear forms: it sends `f` to
`∑ y, f(-y₁, y₀) (y₀ X + y₁ Y)^(ℓ-1-n)`. Their composite vanishes because a polynomial of degree
`ℓ - 1` in two variables has values on `𝔽_ℓ²` summing to zero, and exactness follows by counting
dimensions: `ℓ + 1 = (n + 1) + (ℓ - n)`.

Maps out of the homogeneous functions into any representation `V` of `GL₂(ℤ_ℓ)` are built from
suitable families of vectors of `V` indexed by `𝔽_ℓ²` (`TauCeti.homogeneousFunctionsLift`). This is
how an irreducible representation is recognised as a quotient of the principal series.

## Main definitions

* `TauCeti.homogeneousFunctions ℓ k n`: the functions `𝔽_ℓ² → k` homogeneous of degree `n`.
* `TauCeti.homogeneousFunctionsRep ℓ k n m`: the action of `GL₂(ℤ_ℓ)` on them, twisted by `det^m`.
* `TauCeti.homogeneousFunctionsLift`: the intertwining map `f ↦ ∑ y, f(-y₁, y₀) u(y)`.
* `TauCeti.serreWeightToHomogeneousFunctions ℓ k n m`: the values of a form on `𝔽_ℓ²`.
* `TauCeti.homogeneousFunctionsToSerreWeight ℓ k n m`: the pairing with powers of linear forms.

## Main results

* `TauCeti.finrank_homogeneousFunctions`: for `0 < n`, the homogeneous functions of degree `n` have
  dimension `ℓ + 1`. `TauCeti.finrank_homogeneousFunctions_le` is the upper bound, for every `n`.
* `TauCeti.homogeneousFunctionsLift_ne_zero`: a criterion for a map out of them to be nonzero.
* `TauCeti.serreWeightToHomogeneousFunctions_injective`,
  `TauCeti.range_serreWeightToHomogeneousFunctions`,
  `TauCeti.homogeneousFunctionsToSerreWeight_surjective`: exactness of the sequence above.

## References

* C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over `ℚ`:
  wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), §1.3, p. 854, for the Serre weights.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [CharP k ℓ]

/-- **The functions `f : 𝔽_ℓ² → k` homogeneous of degree `n`**: `f (a • x) = a ^ n * f x` for every
`a ∈ 𝔽_ℓ`, including `a = 0`, so that `f 0 = 0` when `0 < n`. -/
def homogeneousFunctions (n : ℕ) : Submodule k ((Fin 2 → ZMod ℓ) → k) where
  carrier := {f | ∀ (a : ZMod ℓ) x, f (a • x) = ZMod.castHom dvd_rfl k a ^ n * f x}
  zero_mem' := by simp
  add_mem' hf hg a x := by simp only [Pi.add_apply, hf a x, hg a x, mul_add]
  smul_mem' c f hf a x := by simp only [Pi.smul_apply, hf a x, smul_eq_mul, mul_left_comm]

variable {ℓ k}

/-- A function is homogeneous of degree `n` when `f (a • x) = a ^ n * f x` for `a ∈ 𝔽_ℓ`. -/
@[simp]
theorem mem_homogeneousFunctions_iff {n : ℕ} {f : (Fin 2 → ZMod ℓ) → k} :
    f ∈ homogeneousFunctions ℓ k n ↔
      ∀ (a : ZMod ℓ) x, f (a • x) = ZMod.castHom dvd_rfl k a ^ n * f x :=
  Iff.rfl

variable (ℓ k) in
/-- **The representation of `GL₂(ℤ_ℓ)` on the functions `𝔽_ℓ² → k` homogeneous of degree `n`**,
twisted by `det^m`: with `r(g)` the reduction of `g` modulo `ℓ`, `g` sends a homogeneous function
`f` to `x ↦ det(r(g))^m f(r(g)ᵀ x)`. For `0 < n` it is a mod `ℓ` principal series of `GL₂(𝔽_ℓ)`; for
`n = 0` its functions are the constants. -/
noncomputable def homogeneousFunctionsRep (n : ℕ) (m : ℤ) :
    Representation k (GL (Fin 2) ℤ_[ℓ]) (homogeneousFunctions ℓ k n) where
  toFun g :=
    { toFun := fun f ↦ ⟨fun x ↦ ZMod.castHom dvd_rfl k
          (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ m *
            (f : (Fin 2 → ZMod ℓ) → k)
              ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ))ᵀ *ᵥ x),
        fun a x ↦ by dsimp only; rw [mulVec_smul, f.property, mul_left_comm]⟩
      map_add' := fun f f' ↦ Subtype.ext (funext fun x ↦ by simp [mul_add])
      map_smul' := fun c f ↦ Subtype.ext (funext fun x ↦ by simp [mul_left_comm]) }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp)
  map_mul' g h := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    simp [mul_zpow, mul_assoc, mulVec_mulVec, transpose_mul])

/-- `g` sends a homogeneous function `f` to `x ↦ det(r(g))^m f(r(g)ᵀ x)`. -/
@[simp]
theorem coe_homogeneousFunctionsRep_apply {n : ℕ} {m : ℤ} (g : GL (Fin 2) ℤ_[ℓ])
    (f : homogeneousFunctions ℓ k n) (x : Fin 2 → ZMod ℓ) :
    (homogeneousFunctionsRep ℓ k n m g f : (Fin 2 → ZMod ℓ) → k) x =
      ZMod.castHom dvd_rfl k
        (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ m *
          (f : (Fin 2 → ZMod ℓ) → k)
            ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ))ᵀ *ᵥ x) :=
  (rfl)

variable (ℓ k) in
/-- The values of a homogeneous function at `(0, 1)` and at the points `(1, t)`, one on each line of
`𝔽_ℓ²`. -/
private def homogeneousFunctionsLineValues (n : ℕ) :
    homogeneousFunctions ℓ k n →ₗ[k] (Option (ZMod ℓ) → k) :=
  LinearMap.pi fun o ↦ (LinearMap.proj (o.elim ![0, 1] fun t ↦ ![1, t])).comp
    (homogeneousFunctions ℓ k n).subtype

private theorem homogeneousFunctionsLineValues_injective (n : ℕ) :
    Function.Injective (homogeneousFunctionsLineValues ℓ k n) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Subtype.ext (funext fun x ↦ ?_)
  have h0 : (f : (Fin 2 → ZMod ℓ) → k) ![0, 1] = 0 := congrFun hf none
  have h1 (t : ZMod ℓ) : (f : (Fin 2 → ZMod ℓ) → k) ![1, t] = 0 := congrFun hf (some t)
  by_cases hx : x 0 = 0
  · have : x = x 1 • ![0, 1] := by ext i; fin_cases i <;> simp [hx]
    rw [this, f.property, h0, mul_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
  · have : x = x 0 • ![1, (x 0)⁻¹ * x 1] := by ext i; fin_cases i <;> simp [hx]
    rw [this, f.property, h1, mul_zero, ZeroMemClass.coe_zero, Pi.zero_apply]

private theorem homogeneousFunctionsLineValues_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (homogeneousFunctionsLineValues ℓ k n) := by
  intro c
  -- Extend the prescribed values along each line by homogeneity.
  refine ⟨⟨fun x ↦ if x 0 = 0 then ZMod.castHom dvd_rfl k (x 1) ^ n * c none
    else ZMod.castHom dvd_rfl k (x 0) ^ n * c (some ((x 0)⁻¹ * x 1)), fun a x ↦ ?_⟩, ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · simp [hn.ne']
    · by_cases hx : x 0 = 0 <;> simp [hx, ha, mul_pow, mul_assoc]
  · funext o
    cases o <;> simp [homogeneousFunctionsLineValues]

/-- **The homogeneous functions of degree `n` have dimension at most `ℓ + 1`**: they are determined
by their values at `(0, 1)` and at the points `(1, t)`, one on each line of `𝔽_ℓ²`. For `0 < n` this
is an equality (`TauCeti.finrank_homogeneousFunctions`). -/
theorem finrank_homogeneousFunctions_le (n : ℕ) :
    Module.finrank k (homogeneousFunctions ℓ k n) ≤ ℓ + 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective
    (homogeneousFunctionsLineValues_injective (ℓ := ℓ) (k := k) n)

/-- **For `0 < n` the homogeneous functions of degree `n` have dimension `ℓ + 1`**, the number of
lines of `𝔽_ℓ²`: the value at one nonzero point of each line can be prescribed freely. For `n = 0`
they are the constants, of dimension `1`. -/
theorem finrank_homogeneousFunctions {n : ℕ} (hn : 0 < n) :
    Module.finrank k (homogeneousFunctions ℓ k n) = ℓ + 1 := by
  simpa using (LinearEquiv.ofBijective (homogeneousFunctionsLineValues ℓ k n)
    ⟨homogeneousFunctionsLineValues_injective n,
      homogeneousFunctionsLineValues_surjective hn⟩).finrank_eq

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (GL (Fin 2) ℤ_[ℓ]) V}

/-- **Intertwining maps out of the homogeneous functions.** A family of vectors `u y` of a
representation `ρ` of `GL₂(ℤ_ℓ)`, indexed by `y ∈ 𝔽_ℓ²` and satisfying
`ρ g (u y) = det(r(g))^(m+n) u (r(g) y)`, gives the intertwining map
`f ↦ ∑ y, f(-y₁, y₀) u(y)` from the functions homogeneous of degree `n`, twisted by `det^m`. -/
noncomputable def homogeneousFunctionsLift {n : ℕ} {m : ℤ} (u : (Fin 2 → ZMod ℓ) → V)
    (hu : ∀ g y, ρ g (u y) = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ (m + n) •
        u ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y)) :
    (homogeneousFunctionsRep ℓ k n m).IntertwiningMap ρ :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (∑ y : Fin 2 → ZMod ℓ, ((LinearMap.proj ![-y 1, y 0]).comp
      (homogeneousFunctions ℓ k n).subtype).smulRight (u y)) fun g f ↦ by
    set γ := GeneralLinearGroup.map PadicInt.toZMod g
    have hγ : Function.Bijective
        fun y : Fin 2 → ZMod ℓ ↦ (γ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y :=
      Finite.injective_iff_bijective.mp (mulVec_injective_of_isUnit γ.isUnit)
    have hdet : ZMod.castHom dvd_rfl k (GeneralLinearGroup.det γ : ZMod ℓ) ≠ 0 :=
      (map_ne_zero _).mpr (GeneralLinearGroup.det γ).ne_zero
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearMap.proj_apply, coe_homogeneousFunctionsRep_apply, map_sum,
      map_smul, hu]
    rw [← hγ.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [transpose_mulVec_quarterTurn_mulVec, f.property, smul_smul, zpow_add₀ hdet, zpow_natCast]
    congr 1
    rw [GeneralLinearGroup.val_det_apply]
    ring

/-- The value of `TauCeti.homogeneousFunctionsLift` at `f` is `∑ y, f(-y₁, y₀) u(y)`. -/
@[simp]
theorem homogeneousFunctionsLift_apply {n : ℕ} {m : ℤ} (u : (Fin 2 → ZMod ℓ) → V)
    (hu : ∀ g y, ρ g (u y) = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ (m + n) •
        u ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y))
    (f : homogeneousFunctions ℓ k n) :
    homogeneousFunctionsLift (m := m) u hu f =
      ∑ y : Fin 2 → ZMod ℓ, (f : (Fin 2 → ZMod ℓ) → k) ![-y 1, y 0] • u y := by
  simp [homogeneousFunctionsLift, LinearMap.intertwiningMap_of_isIntertwiningMap]

/-- **A criterion for a map out of the homogeneous functions to be nonzero.** For `0 < n < ℓ`, the
map of `TauCeti.homogeneousFunctionsLift` is nonzero when `u (1, 0) ≠ 0` and
`u (a, 0) = a^(ℓ-1-n) u (1, 0)` for `a ≠ 0`: it takes the value `-u (1, 0)`. -/
theorem homogeneousFunctionsLift_ne_zero {n : ℕ} (hn : 0 < n) (hnℓ : n < ℓ) {m : ℤ}
    (u : (Fin 2 → ZMod ℓ) → V)
    (hu : ∀ g y, ρ g (u y) = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ (m + n) •
        u ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y))
    (hu1 : u ![1, 0] ≠ 0)
    (hua : ∀ a : ZMod ℓ, a ≠ 0 → u ![a, 0] = ZMod.castHom dvd_rfl k a ^ (ℓ - 1 - n) • u ![1, 0]) :
    homogeneousFunctionsLift (m := m) u hu ≠ 0 := by
  classical
  -- The function supported on the second axis, where it is the `n`-th power of the coordinate.
  let f : homogeneousFunctions ℓ k n :=
    ⟨fun x ↦ if x 0 = 0 then ZMod.castHom dvd_rfl k (x 1) ^ n else 0, fun a x ↦ by
      rcases eq_or_ne a 0 with rfl | ha
      · simp [hn.ne']
      · by_cases hx : x 0 = 0 <;> simp [hx, ha, mul_pow]⟩
  intro h
  have hf := DFunLike.congr_fun h f
  rw [homogeneousFunctionsLift_apply] at hf
  have hsum : ∑ y : Fin 2 → ZMod ℓ, (f : (Fin 2 → ZMod ℓ) → k) ![-y 1, y 0] • u y =
      ∑ a : ZMod ℓ, (ZMod.castHom dvd_rfl k a ^ (ℓ - 1)) • u ![1, 0] := by
    rw [← (finTwoArrowEquiv (ZMod ℓ)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [f, hb]) (by simp)]
    rcases eq_or_ne a 0 with rfl | ha
    · have h1 : ℓ - 1 ≠ 0 := by omega
      simp [f, hn.ne', h1]
    · have : (f : (Fin 2 → ZMod ℓ) → k) ![-(finTwoArrowEquiv (ZMod ℓ)).symm (a, 0) 1,
          (finTwoArrowEquiv (ZMod ℓ)).symm (a, 0) 0] = ZMod.castHom dvd_rfl k a ^ n := by simp [f]
      rw [this, finTwoArrowEquiv_symm_apply, hua a ha, smul_smul, ← pow_add]
      congr 2
      omega
  have hcard : ∑ a : ZMod ℓ, ZMod.castHom dvd_rfl k a ^ (ℓ - 1) = -1 := by
    have := congrArg (ZMod.castHom dvd_rfl k) (FiniteField.sum_pow_of_ne_zero (ZMod ℓ) (ℓ - 1)
      (by omega))
    simpa [ZMod.card] using this
  rw [hsum, ← Finset.sum_smul, hcard, neg_one_smul] at hf
  exact hu1 (neg_eq_zero.mp hf)

/-- The values on `𝔽_ℓ²` of a form of degree `n` are homogeneous of degree `n`. -/
private theorem pi_binaryFormEval_mem_homogeneousFunctions {n : ℕ}
    (P : homogeneousSubmodule (Fin 2) k n) :
    LinearMap.pi (fun x : Fin 2 → ZMod ℓ ↦ binaryFormEval k n (ZMod.castHom dvd_rfl k ∘ x)) P ∈
      homogeneousFunctions ℓ k n := by
  refine mem_homogeneousFunctions_iff.mpr fun a x ↦ ?_
  have h : ZMod.castHom dvd_rfl k ∘ (a • x) =
      ZMod.castHom dvd_rfl k a • (ZMod.castHom dvd_rfl k ∘ x) := by
    ext i; simp
  simpa [h, ← aeval_eq_eval] using IsHomogeneous.aeval_smul
    ((mem_homogeneousSubmodule _ _).mp P.property) (ZMod.castHom dvd_rfl k a)
      (ZMod.castHom dvd_rfl k ∘ x)

variable (ℓ k) in
/-- **The values of a form on `𝔽_ℓ²`**, as an intertwining map from the Serre weight
`σ_{n,m} = Sym^n k² ⊗ det^m` to the homogeneous functions of degree `n`. -/
noncomputable def serreWeightToHomogeneousFunctions (n : ℕ) (m : ℤ) :
    (serreWeight ℓ k n m).IntertwiningMap (homogeneousFunctionsRep ℓ k n m) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((LinearMap.pi fun x ↦ binaryFormEval k n (ZMod.castHom dvd_rfl k ∘ x)).codRestrict
      (homogeneousFunctions ℓ k n) pi_binaryFormEval_mem_homogeneousFunctions) fun g P ↦ by
    refine Subtype.ext (funext fun x ↦ ?_)
    have h : ZMod.castHom dvd_rfl k ∘
        ((GeneralLinearGroup.map PadicInt.toZMod g : Matrix (Fin 2) (Fin 2) (ZMod ℓ))ᵀ *ᵥ x) =
        (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)
          (GeneralLinearGroup.map PadicInt.toZMod g) : Matrix (Fin 2) (Fin 2) k)ᵀ *ᵥ
            (ZMod.castHom dvd_rfl k ∘ x) :=
      funext (RingHom.map_mulVec _ _ _)
    simp only [LinearMap.codRestrict_apply, LinearMap.pi_apply, binaryFormEval_apply,
      coe_homogeneousFunctionsRep_apply, coe_serreWeight_apply, smul_eval, eval_polynomialAction, h,
      GeneralLinearGroup.map_det]
    simp

/-- `TauCeti.serreWeightToHomogeneousFunctions` sends a form to its values. -/
@[simp]
theorem coe_serreWeightToHomogeneousFunctions_apply {n : ℕ} {m : ℤ}
    (P : homogeneousSubmodule (Fin 2) k n) (x : Fin 2 → ZMod ℓ) :
    (serreWeightToHomogeneousFunctions ℓ k n m P : (Fin 2 → ZMod ℓ) → k) x =
      eval (ZMod.castHom dvd_rfl k ∘ x) (P : MvPolynomial (Fin 2) k) :=
  binaryFormEval_apply _ P

omit [Fact ℓ.Prime] in
/-- For `y ∈ 𝔽_ℓ²`, the binary form `TauCeti.linearFormPow k r y₁ (-y₀)` is `(y₀ X + y₁ Y) ^ r`. -/
private theorem coe_linearFormPow_castHom (r : ℕ) (y : Fin 2 → ZMod ℓ) :
    (linearFormPow k r (ZMod.castHom dvd_rfl k (y 1)) (-ZMod.castHom dvd_rfl k (y 0)) :
      MvPolynomial (Fin 2) k) = (∑ j, C (ZMod.castHom dvd_rfl k (y j)) * X j) ^ r := by
  simp [Fin.sum_univ_two, add_comm]

private theorem serreWeight_linearFormPow {r : ℕ} {m : ℤ} (g : GL (Fin 2) ℤ_[ℓ])
    (y : Fin 2 → ZMod ℓ) :
    serreWeight ℓ k r m g (linearFormPow k r (ZMod.castHom dvd_rfl k (y 1))
      (-ZMod.castHom dvd_rfl k (y 0))) = ZMod.castHom dvd_rfl k
      (GeneralLinearGroup.det (GeneralLinearGroup.map PadicInt.toZMod g) : ZMod ℓ) ^ m •
        linearFormPow k r
          (ZMod.castHom dvd_rfl k (((GeneralLinearGroup.map PadicInt.toZMod g :
            Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y) 1))
          (-ZMod.castHom dvd_rfl k (((GeneralLinearGroup.map PadicInt.toZMod g :
            Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y) 0)) := by
  refine Subtype.ext ?_
  have h := polynomialAction_sum_C_mul_X (GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)
    (GeneralLinearGroup.map PadicInt.toZMod g) : Matrix (Fin 2) (Fin 2) k)
      (ZMod.castHom dvd_rfl k ∘ y)
  have h' (i : Fin 2) : ((GeneralLinearGroup.map (ZMod.castHom dvd_rfl k)
      (GeneralLinearGroup.map PadicInt.toZMod g) : Matrix (Fin 2) (Fin 2) k) *ᵥ
        (ZMod.castHom dvd_rfl k ∘ y)) i = ZMod.castHom dvd_rfl k
          (((GeneralLinearGroup.map PadicInt.toZMod g :
            Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ y) i) :=
    (RingHom.map_mulVec _ _ _ i).symm
  simp only [Function.comp_apply, h'] at h
  rw [coe_serreWeight_apply, Submodule.coe_smul, coe_linearFormPow_castHom,
    coe_linearFormPow_castHom, map_pow, h, GeneralLinearGroup.map_det]
  simp

variable (ℓ k) in
/-- **The pairing of a homogeneous function with powers of linear forms**, as an intertwining map
from the homogeneous functions of degree `n` to the Serre weight
`σ_{ℓ-1-n,m+n} = Sym^(ℓ-1-n) k² ⊗ det^(m+n)`. -/
noncomputable def homogeneousFunctionsToSerreWeight (n : ℕ) (m : ℤ) :
    (homogeneousFunctionsRep ℓ k n m).IntertwiningMap (serreWeight ℓ k (ℓ - 1 - n) (m + n)) :=
  homogeneousFunctionsLift (fun y ↦ linearFormPow k (ℓ - 1 - n) (ZMod.castHom dvd_rfl k (y 1))
    (-ZMod.castHom dvd_rfl k (y 0))) serreWeight_linearFormPow

/-- `TauCeti.homogeneousFunctionsToSerreWeight` sends `f` to
`∑ y, f(-y₁, y₀) (y₀ X + y₁ Y)^(ℓ-1-n)`. -/
@[simp]
theorem coe_homogeneousFunctionsToSerreWeight_apply {n : ℕ} {m : ℤ}
    (f : homogeneousFunctions ℓ k n) :
    (homogeneousFunctionsToSerreWeight ℓ k n m f : MvPolynomial (Fin 2) k) =
      ∑ y : Fin 2 → ZMod ℓ, (f : (Fin 2 → ZMod ℓ) → k) ![-y 1, y 0] •
        (∑ j, C (ZMod.castHom dvd_rfl k (y j)) * X j) ^ (ℓ - 1 - n) := by
  simp [homogeneousFunctionsToSerreWeight, homogeneousFunctionsLift_apply, add_comm]

/-- For `0 < n < ℓ`, the pairing with powers of linear forms is nonzero. -/
theorem homogeneousFunctionsToSerreWeight_ne_zero {n : ℕ} (hn : 0 < n) (hnℓ : n < ℓ) (m : ℤ) :
    homogeneousFunctionsToSerreWeight ℓ k n m ≠ 0 := by
  refine homogeneousFunctionsLift_ne_zero hn hnℓ _ _ (fun h ↦ ?_) fun a _ ↦ Subtype.ext ?_
  · have := congrArg Subtype.val h
    simp at this
  · simp [mul_pow, smul_eq_C_mul]

/-- **The two maps compose to zero**: for `n < ℓ`, the values of a form of degree `n` pair to zero
with the `(ℓ - 1 - n)`-th powers of linear forms, since the values on `𝔽_ℓ²` of a polynomial of
degree `ℓ - 1` sum to zero. -/
@[simp]
theorem homogeneousFunctionsToSerreWeight_serreWeightToHomogeneousFunctions {n : ℕ} (hnℓ : n < ℓ)
    {m : ℤ} (P : homogeneousSubmodule (Fin 2) k n) :
    homogeneousFunctionsToSerreWeight ℓ k n m
      (serreWeightToHomogeneousFunctions ℓ k n m P) = 0 := by
  refine Subtype.ext ?_
  let φ : ZMod ℓ →+* MvPolynomial (Fin 2) k := C.comp (ZMod.castHom dvd_rfl k)
  let Q : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k) :=
    aeval ![-X 1, X 0] (P : MvPolynomial (Fin 2) k) * (∑ j, C (X j) * X j) ^ (ℓ - 1 - n)
  have hQ : Q.IsHomogeneous (1 * n + 1 * (ℓ - 1 - n)) := by
    refine IsHomogeneous.mul (IsHomogeneous.aeval ((mem_homogeneousSubmodule _ _).mp P.property) _
      fun i ↦ ?_) ((IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _).pow _)
    fin_cases i
    · exact (isHomogeneous_X _ _).neg
    · exact isHomogeneous_X _ _
  have h2 := (Fact.out : ℓ.Prime).two_le
  have hsum := MvPolynomial.sum_eval_comp_eq_zero φ Q (hQ.totalDegree_le.trans_lt (by
    rw [ZMod.card, Fintype.card_fin]
    omega))
  rw [coe_homogeneousFunctionsToSerreWeight_apply, ZeroMemClass.coe_zero, ← hsum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : eval (φ ∘ y) (aeval ![-X 1, X 0] (P : MvPolynomial (Fin 2) k)) =
      C (eval (ZMod.castHom dvd_rfl k ∘ ![-y 1, y 0]) (P : MvPolynomial (Fin 2) k)) := by
    rw [map_aeval, eval₂_comp, coe_eval₂Hom]
    congr 1
    · ext a : 1
      rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, algebraMap_eq]
      exact eval_C _
    · ext1 i
      fin_cases i <;> simp [φ]
  rw [coe_serreWeightToHomogeneousFunctions_apply, map_mul, h1, smul_eq_C_mul, map_pow]
  simp [φ, mul_comm]

/-- For `n < ℓ`, a form of degree `n` is determined by its values on `𝔽_ℓ²`. -/
theorem serreWeightToHomogeneousFunctions_injective {n : ℕ} (hnℓ : n < ℓ) (m : ℤ) :
    Function.Injective (serreWeightToHomogeneousFunctions ℓ k n m) := by
  have := isIrreducible_serreWeight (k := k) hnℓ m
  refine (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right fun h ↦ ?_
  have := congrFun (congrArg Subtype.val
    (DFunLike.congr_fun h ⟨X 0 ^ n, isHomogeneous_X_pow 0 n⟩)) ![1, 0]
  rw [coe_serreWeightToHomogeneousFunctions_apply] at this
  simp at this

/-- For `0 < n < ℓ`, the pairing with powers of linear forms is surjective. For `n = 0` it is
zero. -/
theorem homogeneousFunctionsToSerreWeight_surjective {n : ℕ} (hn : 0 < n) (hnℓ : n < ℓ) (m : ℤ) :
    Function.Surjective (homogeneousFunctionsToSerreWeight ℓ k n m) := by
  have := isIrreducible_serreWeight (k := k) (ℓ := ℓ) (n := ℓ - 1 - n) (by omega) (m + n)
  exact (Representation.IsIrreducible.surjective_or_eq_zero _).resolve_right
    (homogeneousFunctionsToSerreWeight_ne_zero hn hnℓ m)

/-- **Exactness in the middle**: for `n < ℓ` the sequence
`σ_{n,m} → homogeneous functions of degree n → σ_{ℓ-1-n,m+n}` is exact at the homogeneous functions.
For `0 < n < ℓ` the first map is also injective
(`TauCeti.serreWeightToHomogeneousFunctions_injective`) and the second surjective
(`TauCeti.homogeneousFunctionsToSerreWeight_surjective`), so the mod `ℓ` principal series is an
extension of two Serre weights. For `n = 0` the homogeneous functions are the constants, all of them
values of forms of degree `0`, and the second map is zero. -/
theorem range_serreWeightToHomogeneousFunctions {n : ℕ} (hnℓ : n < ℓ) (m : ℤ) :
    LinearMap.range (serreWeightToHomogeneousFunctions ℓ k n m).toLinearMap =
      LinearMap.ker (homogeneousFunctionsToSerreWeight ℓ k n m).toLinearMap := by
  have hle : LinearMap.range (serreWeightToHomogeneousFunctions ℓ k n m).toLinearMap ≤
      LinearMap.ker (homogeneousFunctionsToSerreWeight ℓ k n m).toLinearMap := by
    rintro _ ⟨P, rfl⟩
    exact homogeneousFunctionsToSerreWeight_serreWeightToHomogeneousFunctions hnℓ P
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- The homogeneous functions of degree `0` are the constant functions.
    refine le_antisymm hle fun f _ ↦ ⟨⟨C ((f : (Fin 2 → ZMod ℓ) → k) 0), isHomogeneous_C _ _⟩, ?_⟩
    refine Subtype.ext (funext fun x ↦ ?_)
    have h := f.property 0 x
    rw [zero_smul, pow_zero, one_mul] at h
    simp [h]
  · refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := (homogeneousFunctionsToSerreWeight ℓ k n m).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (homogeneousFunctionsToSerreWeight_surjective hn hnℓ m),
      finrank_top, finrank_homogeneousSubmodule_fin_two] at h1
    rw [LinearMap.finrank_range_of_inj (serreWeightToHomogeneousFunctions_injective hnℓ m),
      finrank_homogeneousSubmodule_fin_two]
    have := finrank_homogeneousFunctions_le (ℓ := ℓ) (k := k) n
    omega

end TauCeti
