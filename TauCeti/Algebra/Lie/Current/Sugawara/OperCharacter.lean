/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Poisson

/-!
# The central character of an oper

Let `L` be a nontrivial finite-dimensional Lie algebra over a field `K` of characteristic zero, with
nondegenerate Killing form `κ_L`. Let `Φ` be an invariant symmetric form and `a` a central value at
the critical level `2 a Φ = κ_L`, and let `Z` be the center of the completed enveloping algebra
`Û`. Suppose that the Segal--Sugawara modes `Sₙ` topologically generate `Z`, as they do when `L` is
isomorphic to `sl₂` (`TauCeti.CurrentAlgebra.sugawaraCenterHom_surjective_of_lieEquiv_slTwo`).

Then the homomorphism `ψ` from the functions of a `PGL₂`-oper coordinate `q = ∑ⱼ q_j tʲ` to `Z`,
`q_j ↦ (6 / dim L) S_{-j-2}` (`TauCeti.CurrentAlgebra.sugawaraOperHom`), is an isomorphism of
topological algebras. So every Laurent series `q` over a commutative `K`-algebra `R` has a central
character `χ_q : Z → R`, evaluation at `q` after `ψ⁻¹`. It is given by

`χ_q(Sₙ) = (dim L / 6) q_{-n-2}`.

For the discrete topology on `R`, the map `q ↦ χ_q` is a bijection from the Laurent series over `R`
onto the continuous characters `Z → R`. For `R = K` its inverse is the oper coordinate
`TauCeti.CurrentAlgebra.sugawaraOperCoordinate`.

**Coordinate changes.** For `R = K` the bijection is equivariant: if the oper coordinate `q` is
replaced by its pullback `q^φ = (φ')² q(φ) - (1/2) {φ, t}` along a formal coordinate `φ`, then

`χ_(q^φ) = χ_q ∘ a_φ⁻¹`,

where `a_φ` is the automorphism of `Û` substituting `φ`. For `φ = u t` both sides take the value
`u⁻ⁿ χ_q(Sₙ)` at `Sₙ`.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraOperEquiv`: the isomorphism `ψ`.
* `TauCeti.CurrentAlgebra.operCentralCharacter`: the central character `χ_q`.
* `TauCeti.CurrentAlgebra.operCentralCharacterEquiv`: the Laurent series over a discrete `R` are the
  continuous characters of the critical center with values in `R`.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraOperHom_mem_centerOrderIdeal_iff`: `ψ` matches the filtrations.
* `TauCeti.CurrentAlgebra.sugawaraOperEquiv_symm_criticalSugawaraMode`: the generator law of `ψ⁻¹`.
* `TauCeti.CurrentAlgebra.operCentralCharacter_sugawaraMode`: the values of `χ_q` on the modes.
* `TauCeti.CurrentAlgebra.operCentralCharacter_map`: the characters `χ_q` are natural in `R`.
* `TauCeti.CurrentAlgebra.operCentralCharacter_operCoordChange`: the coordinate character equation.

The case of `sl₂` is `TauCeti.CurrentAlgebra.slTwoFeiginFrenkelEquiv` and
`TauCeti.CurrentAlgebra.slTwoCentralCharacterEquiv`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5 for the action of coordinate changes on the Segal--Sugawara operators and on projective
  connections, and §4.3 for the center and its characters.
-/

public section

noncomputable section

open scoped LaurentSeries
open TauCeti.LaurentCoordinateAlgebra TauCeti.ProjectiveGeneralLinear

namespace TauCeti.CurrentAlgebra

section General

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

/-! ### The functions on opers and the critical center -/

/-- The scalar `6 / dim L` as a unit of `K`. -/
private def operScale (h6 : (6 : K) ≠ 0) (hL : (Module.finrank K L : K) ≠ 0) : Kˣ :=
  Units.mk0 (6 / Module.finrank K L : K) (div_ne_zero h6 hL)

/-- The homomorphism `TauCeti.CurrentAlgebra.sugawaraOperHom` is
`TauCeti.CurrentAlgebra.sugawaraCenterHom` after rescaling the coordinates by `6 / dim L`. -/
private theorem sugawaraCenterHom_scaleEquiv (h6 : (6 : K) ≠ 0)
    (hL : (Module.finrank K L : K) ≠ 0) (x : LaurentCoordinateAlgebra Unit K) :
    sugawaraCenterHom h (scaleEquiv (operScale h6 hL) x) = sugawaraOperHom hΦ hΦs h x := by
  refine DFunLike.congr_fun
    (f := (sugawaraCenterHom h).comp (scaleEquiv (operScale h6 hL)).toAlgEquiv.toAlgHom)
    (algHom_ext_of_continuous ((continuous_sugawaraCenterHom h).comp (scaleEquiv _).continuous)
      (continuous_sugawaraOperHom hΦ hΦs h) fun () j ↦ ?_) x
  simp [operScale]

/-- The image of `x` in the critical center vanishes in `U / I_N` exactly when the projection of `x`
to the polynomial ring `K[q_j : j ≥ -2 N]` is zero, if `6` and `dim L` are nonzero in `K`. -/
theorem sugawaraOperHom_mem_centerOrderIdeal_iff (h6 : (6 : K) ≠ 0)
    (hL : (Module.finrank K L : K) ≠ 0) {N : ℕ} {x : LaurentCoordinateAlgebra Unit K} :
    sugawaraOperHom hΦ hΦs h x ∈ centerOrderIdeal Φ hΦ hΦs a N ↔ proj (2 * N) x = 0 := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := K) <|
    Nat.pos_of_ne_zero fun h0 ↦ hL (by simp [h0])
  rw [← sugawaraCenterHom_scaleEquiv h h6 hL, sugawaraCenterHom_mem_centerOrderIdeal_iff,
    proj_scaleEquiv_eq_zero_iff]

variable [CharZero K] [Nontrivial L]
  (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h))

/-- **The functions on `PGL₂`-opers are the critical center**, if the Segal--Sugawara modes
topologically generate it: the isomorphism of topological algebras
`TauCeti.CurrentAlgebra.sugawaraOperHom`, `q_j ↦ (6 / dim L) S_{-j-2}`. -/
def sugawaraOperEquiv : LaurentCoordinateAlgebra Unit K ≃A[K] Z :=
  (scaleEquiv (operScale (L := L) (by norm_num)
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne'))).trans (sugawaraCenterEquiv h hs)

/-- The isomorphism is given by `TauCeti.CurrentAlgebra.sugawaraOperHom`. -/
@[simp]
theorem sugawaraOperEquiv_apply (x : LaurentCoordinateAlgebra Unit K) :
    sugawaraOperEquiv h hs x = sugawaraOperHom hΦ hΦs h x := by
  rw [sugawaraOperEquiv, ContinuousAlgEquiv.trans_apply, sugawaraCenterEquiv_apply,
    sugawaraCenterHom_scaleEquiv]

/-- The inverse isomorphism undoes `TauCeti.CurrentAlgebra.sugawaraOperHom`. -/
-- `simp↓` applies this before `sugawaraOperHom_coord` rewrites the argument.
@[simp↓]
theorem sugawaraOperEquiv_symm_sugawaraOperHom (x : LaurentCoordinateAlgebra Unit K) :
    (sugawaraOperEquiv h hs).symm (sugawaraOperHom hΦ hΦs h x) = x := by
  rw [← sugawaraOperEquiv_apply h hs, ContinuousAlgEquiv.symm_apply_apply]

/-- **The generator law** for the inverse isomorphism: `Sₙ ↦ (dim L / 6) q_{-n-2}`. -/
@[simp]
theorem sugawaraOperEquiv_symm_criticalSugawaraMode (n : ℤ) :
    (sugawaraOperEquiv h hs).symm (criticalSugawaraMode hΦ hΦs h n) =
      (Module.finrank K L / 6 : K) • coord () (-n - 2) := by
  have : (Module.finrank K L : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [ContinuousAlgEquiv.symm_apply_eq, sugawaraOperEquiv_apply, map_smul, sugawaraOperHom_coord]
  simp [smul_smul, this]

/-- The generator law for the inverse isomorphism, for `Sₙ` as an element of `Û` which is
central. -/
@[simp]
theorem sugawaraOperEquiv_symm_sugawaraMode (n : ℤ) :
    (sugawaraOperEquiv h hs).symm ⟨_, sugawaraMode_mem_center h n⟩ =
      (Module.finrank K L / 6 : K) • coord () (-n - 2) := by
  rw [← criticalSugawaraMode_def hΦ hΦs h, sugawaraOperEquiv_symm_criticalSugawaraMode]

/-! ### Central characters -/

section Character

variable {R : Type*} [CommRing R] [Algebra K R]

/-- **The central character `χ_q` of the `PGL₂`-oper with coordinate `q`**: the character of the
critical center which on the functions of opers is evaluation at `q`. Here `q` is a Laurent series
over a commutative `K`-algebra `R`, and the character has values in `R`. -/
def operCentralCharacter (q : R⸨X⸩) : Z →ₐ[K] R :=
  (eval (fun _ ↦ q) (exists_isPoleBound _)).comp (sugawaraOperEquiv h hs).symm.toAlgEquiv.toAlgHom

/-- The central character `χ_q` is the inverse of `TauCeti.CurrentAlgebra.sugawaraOperEquiv`
followed by evaluation at `q`. -/
theorem operCentralCharacter_apply (q : R⸨X⸩) (z : Z) :
    operCentralCharacter h hs q z =
      eval (fun _ ↦ q) (exists_isPoleBound _) ((sugawaraOperEquiv h hs).symm z) :=
  (rfl)

/-- On the functions of opers, `χ_q` is evaluation at `q`. -/
-- `simp↓` applies this before `sugawaraOperHom_coord` rewrites the argument.
@[simp↓]
theorem operCentralCharacter_sugawaraOperHom (q : R⸨X⸩) (x : LaurentCoordinateAlgebra Unit K) :
    operCentralCharacter h hs q (sugawaraOperHom hΦ hΦs h x) =
      eval (fun _ ↦ q) (exists_isPoleBound _) x := by
  rw [operCentralCharacter_apply, sugawaraOperEquiv_symm_sugawaraOperHom]

/-- The central character `χ_q` is continuous, for every topology on `R`. -/
theorem continuous_operCentralCharacter [TopologicalSpace R] (q : R⸨X⸩) :
    Continuous (operCentralCharacter h hs q) :=
  (continuous_eval _).comp (sugawaraOperEquiv h hs).symm.continuous

/-- `χ_q(Sₙ) = (dim L / 6) q_{-n-2}`, for `Sₙ` as the element
`TauCeti.CurrentAlgebra.criticalSugawaraMode` of the center. -/
@[simp]
theorem operCentralCharacter_criticalSugawaraMode (q : R⸨X⸩) (n : ℤ) :
    operCentralCharacter h hs q (criticalSugawaraMode hΦ hΦs h n) =
      (Module.finrank K L / 6 : K) • q.coeff (-n - 2) := by
  rw [operCentralCharacter_apply, sugawaraOperEquiv_symm_criticalSugawaraMode,
    AlgHom.map_smul_of_tower, eval_coord]

/-- `χ_q(Sₙ) = (dim L / 6) q_{-n-2}`. -/
@[simp]
theorem operCentralCharacter_sugawaraMode (q : R⸨X⸩) (n : ℤ) :
    operCentralCharacter h hs q ⟨_, sugawaraMode_mem_center h n⟩ =
      (Module.finrank K L / 6 : K) • q.coeff (-n - 2) := by
  rw [← criticalSugawaraMode_def hΦ hΦs h, operCentralCharacter_criticalSugawaraMode]

/-- **The central characters `χ_q` are natural in the coefficients**: for a homomorphism `f : R → S`
of `K`-algebras, the character of the image of `q` under `f` is `χ_q` followed by `f`. -/
@[simp]
theorem operCentralCharacter_map {S : Type*} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
    (q : R⸨X⸩) :
    operCentralCharacter h hs (q.map f) = f.comp (operCentralCharacter h hs q) := by
  ext z
  simp only [AlgHom.comp_apply, operCentralCharacter_apply]
  exact DFunLike.congr_fun (eval_map (exists_isPoleBound _) f) _

variable (R) in
/-- **The continuous characters of the critical center are the `PGL₂`-opers in canonical form**, for
a commutative `K`-algebra `R` with the discrete topology: the Laurent series `q` over `R`
corresponds to `χ_q`. -/
def operCentralCharacterEquiv [TopologicalSpace R] [DiscreteTopology R] :
    R⸨X⸩ ≃ {χ : Z →ₐ[K] R // Continuous χ} :=
  ((Equiv.funUnique Unit _).symm.trans (continuousCharacterEquiv (k := K) R)).trans <|
    ((sugawaraOperEquiv h hs).toAlgEquiv.arrowCongr AlgEquiv.refl).subtypeEquiv fun χ ↦ by
      simpa [Function.comp_def, ← ContinuousAlgEquiv.symm_toAlgEquiv] using
        (sugawaraOperEquiv h hs).symm.comp_continuous_iff' (g := χ) |>.symm

@[simp]
theorem coe_operCentralCharacterEquiv_apply [TopologicalSpace R] [DiscreteTopology R] (q : R⸨X⸩) :
    (operCentralCharacterEquiv h hs R q).val = operCentralCharacter h hs q := by
  have hq : (uniqueElim q : Unit → R⸨X⸩) = fun _ ↦ q := funext (uniqueElim_const q)
  ext z
  simp [operCentralCharacterEquiv, operCentralCharacter_apply, hq,
    ← ContinuousAlgEquiv.symm_toAlgEquiv]

/-- The Laurent series attached to a central character `χ` has coefficients
`(6 / dim L) χ(S_{-j-2})`. -/
@[simp]
theorem coeff_operCentralCharacterEquiv_symm [TopologicalSpace R] [DiscreteTopology R]
    (χ : {χ : Z →ₐ[K] R // Continuous χ}) (j : ℤ) :
    ((operCentralCharacterEquiv h hs R).symm χ).coeff j =
      (6 / Module.finrank K L : K) • χ.val ⟨_, sugawaraMode_mem_center h (-j - 2)⟩ := by
  obtain ⟨q, rfl⟩ := (operCentralCharacterEquiv h hs R).surjective χ
  have : (Module.finrank K L : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  simp [smul_smul, this]

end Character

section Discrete

variable [TopologicalSpace K] [DiscreteTopology K]

/-- For `R = K` the Laurent series attached to a character is its oper coordinate. -/
@[simp]
theorem operCentralCharacterEquiv_symm_apply (χ : {χ : Z →ₐ[K] K // Continuous χ}) :
    (operCentralCharacterEquiv h hs K).symm χ = sugawaraOperCoordinate h χ.val χ.property := by
  ext j
  rw [coeff_operCentralCharacterEquiv_symm, coeff_sugawaraOperCoordinate, smul_eq_mul]

/-- The oper coordinate of `χ_q` is `q`. -/
@[simp]
theorem sugawaraOperCoordinate_operCentralCharacter (q : K⸨X⸩) :
    sugawaraOperCoordinate h (operCentralCharacter h hs q)
      (continuous_operCentralCharacter h hs q) = q := by
  simpa using (operCentralCharacterEquiv_symm_apply h hs
    (operCentralCharacterEquiv h hs K q)).symm

/-- A continuous character of the critical center is the central character of its oper
coordinate. -/
@[simp]
theorem operCentralCharacter_sugawaraOperCoordinate (χ : Z →ₐ[K] K) (hχ : Continuous χ) :
    operCentralCharacter h hs (sugawaraOperCoordinate h χ hχ) = χ := by
  rw [← operCentralCharacterEquiv_symm_apply h hs ⟨χ, hχ⟩, ← coe_operCentralCharacterEquiv_apply,
    Equiv.apply_symm_apply]

end Discrete

/-! ### Coordinate changes -/

/-- **The coordinate character equation** `χ_(q^φ) = χ_q ∘ a_φ⁻¹`: the central character of the
pullback of an oper along a formal coordinate `φ` is the transport of its central character by the
substitution of `φ`. -/
theorem operCentralCharacter_operCoordChange [Invertible (2 : K)] (φ : FormalCoordinate K)
    (q : K⸨X⸩) :
    operCentralCharacter h hs (operCoordChange φ q) =
      (operCentralCharacter h hs q).comp (Subalgebra.centerCongr
        (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv).symm).toAlgHom := by
  -- The statement does not involve a topology on `K`. The discrete one is introduced only because
  -- the oper coordinate `sugawaraOperCoordinate` is defined for continuous characters.
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have key := sugawaraOperCoordinate_comp_centerCongr_symm h
    (continuous_operCentralCharacter h hs q) (Nat.cast_ne_zero.2 Module.finrank_pos.ne') φ
  rw [sugawaraOperCoordinate_operCentralCharacter] at key
  rw [← key, operCentralCharacter_sugawaraOperCoordinate]

/-- Under the homothety `t ↦ u t` the value of the central character at `Sₙ` is multiplied by
`u⁻ⁿ`. -/
theorem operCentralCharacter_operCoordChange_homothety_sugawaraMode [Invertible (2 : K)] (u : Kˣ)
    (q : K⸨X⸩) (n : ℤ) :
    operCentralCharacter h hs (operCoordChange (FormalCoordinate.homothety u) q)
        ⟨_, sugawaraMode_mem_center h n⟩ =
      (u : K) ^ (-n) * operCentralCharacter h hs q ⟨_, sugawaraMode_mem_center h n⟩ := by
  have hu : (u : K) ^ (-n) = (u : K) ^ 2 * (u : K) ^ (-n - 2) := by
    simp [zpow_sub₀, mul_div_cancel₀]
  simp only [operCentralCharacter_sugawaraMode, operCoordChange_homothety_apply,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, LaurentSeries.coeff_rescale,
    Units.val_zpow_eq_zpow_val, smul_eq_mul, hu]
  ring

end General

end TauCeti.CurrentAlgebra
