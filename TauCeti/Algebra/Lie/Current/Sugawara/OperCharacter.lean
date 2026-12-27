/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel
public import TauCeti.Algebra.Lie.Current.Sugawara.Poisson
import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# The central character of an oper

Let `L` be a nontrivial finite-dimensional Lie algebra over a field `K` of characteristic zero, with
nondegenerate Killing form `κ_L`. Let `Φ` be an invariant symmetric form and `a` a central value at
the critical level `2 a Φ = κ_L`, and let `Z` be the center of the completed enveloping algebra
`Û`. Suppose that the Segal--Sugawara modes `Sₙ` topologically generate `Z`, as they do when `L` is
isomorphic to `sl₂` (`TauCeti.CurrentAlgebra.sugawaraCenterHom_surjective_of_lieEquiv_slTwo`).

Then the homomorphism `ψ` from the functions of a `PGL₂`-oper coordinate `q = ∑ⱼ q_j tʲ` to `Z`,
`q_j ↦ (6 / dim L) S_{-j-2}` (`TauCeti.CurrentAlgebra.sugawaraOperHom`), is an isomorphism of
topological algebras. So every Laurent series `q` over `K` has a central character `χ_q`, evaluation
at `q` after `ψ⁻¹`. It is given by

`χ_q(Sₙ) = (dim L / 6) q_{-n-2}`,

and `q ↦ χ_q` is a bijection from the Laurent series onto the continuous characters `Z → K`, whose
inverse is the oper coordinate `TauCeti.CurrentAlgebra.sugawaraOperCoordinate`.

**Coordinate changes.** The bijection is equivariant: if the oper coordinate `q` is replaced by its
pullback `q^φ = (φ')² q(φ) - (1/2) {φ, t}` along a formal coordinate `φ`, then

`χ_(q^φ) = χ_q ∘ a_φ⁻¹`,

where `a_φ` is the automorphism of `Û` substituting `φ`. For `φ = u t` both sides take the value
`u⁻ⁿ χ_q(Sₙ)` at `Sₙ`.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraOperEquiv`: the isomorphism `ψ`.
* `TauCeti.CurrentAlgebra.operCentralCharacter`: the central character `χ_q`.
* `TauCeti.CurrentAlgebra.operCentralCharacterEquiv`: the Laurent series over `K` are the
  continuous characters of the critical center.

## Main results

* `TauCeti.CurrentAlgebra.operCentralCharacter_sugawaraMode`: the values of `χ_q` on the modes.
* `TauCeti.CurrentAlgebra.operCentralCharacter_operCoordChange`: the coordinate character equation.
* `TauCeti.CurrentAlgebra.coe_slTwoCentralCharacterEquiv_eq_operCentralCharacter`: for `sl₂` these
  are the characters of `TauCeti.CurrentAlgebra.slTwoCentralCharacterEquiv`.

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

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] [Nontrivial L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K L)
  (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

/-! ### The functions on opers and the critical center -/

/-- **The functions on `PGL₂`-opers are the critical center**, if the Segal--Sugawara modes
topologically generate it: the isomorphism of topological algebras
`TauCeti.CurrentAlgebra.sugawaraOperHom`, `q_j ↦ (6 / dim L) S_{-j-2}`. -/
def sugawaraOperEquiv : LaurentCoordinateAlgebra Unit K ≃A[K] Z :=
  (scaleEquiv (Units.mk0 (6 / Module.finrank K L : K)
    (div_ne_zero (by norm_num) (Nat.cast_ne_zero.2 Module.finrank_pos.ne')))).trans
      (sugawaraCenterEquiv h hs)

/-- The isomorphism is given by `TauCeti.CurrentAlgebra.sugawaraOperHom`. -/
@[simp]
theorem sugawaraOperEquiv_apply (x : LaurentCoordinateAlgebra Unit K) :
    sugawaraOperEquiv h hs x = sugawaraOperHom hΦ hΦs h x := by
  refine DFunLike.congr_fun (f := (sugawaraOperEquiv h hs).toAlgEquiv.toAlgHom)
    (algHom_ext_of_continuous (sugawaraOperEquiv h hs).continuous
      (continuous_sugawaraOperHom hΦ hΦs h) fun () j ↦ ?_) x
  have hj : sugawaraCenterHom h (coord () j) = criticalSugawaraMode hΦ hΦs h (-j - 2) :=
    Subtype.ext (by simp)
  simp [sugawaraOperEquiv, hj]

/-! ### Central characters -/

/-- **The central character `χ_q` of the `PGL₂`-oper with coordinate `q`**: the character of the
critical center which on the functions of opers is evaluation at `q`. -/
def operCentralCharacter (q : K⸨X⸩) : Z →ₐ[K] K :=
  (eval (fun _ ↦ q) (exists_isPoleBound _)).comp (sugawaraOperEquiv h hs).symm.toAlgEquiv.toAlgHom

/-- On the functions of opers, `χ_q` is evaluation at `q`. -/
@[simp]
theorem operCentralCharacter_sugawaraOperHom (q : K⸨X⸩) (x : LaurentCoordinateAlgebra Unit K) :
    operCentralCharacter h hs q (sugawaraOperHom hΦ hΦs h x) =
      eval (fun _ ↦ q) (exists_isPoleBound _) x := by
  rw [← sugawaraOperEquiv_apply h hs]
  exact congrArg (eval (fun _ ↦ q) (exists_isPoleBound _))
    ((sugawaraOperEquiv h hs).symm_apply_apply x)

/-- The central character `χ_q` is continuous, for every topology on `K`. -/
theorem continuous_operCentralCharacter [TopologicalSpace K] (q : K⸨X⸩) :
    Continuous (operCentralCharacter h hs q) :=
  (continuous_eval _).comp (sugawaraOperEquiv h hs).symm.continuous

/-- `χ_q(Sₙ) = (dim L / 6) q_{-n-2}`. -/
@[simp]
theorem operCentralCharacter_sugawaraMode (q : K⸨X⸩) (n : ℤ) :
    operCentralCharacter h hs q ⟨_, sugawaraMode_mem_center h n⟩ =
      Module.finrank K L / 6 * q.coeff (-n - 2) := by
  have key := operCentralCharacter_sugawaraOperHom h hs q (coord () (-n - 2))
  have hS : criticalSugawaraMode hΦ hΦs h (-(-n - 2) - 2) = ⟨_, sugawaraMode_mem_center h n⟩ :=
    Subtype.ext (by rw [coe_criticalSugawaraMode, show -(-n - 2) - 2 = n by ring])
  rw [sugawaraOperHom_coord, eval_coord, AlgHom.map_smul_of_tower, hS, smul_eq_mul] at key
  have : (Module.finrank K L : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [← key]
  field_simp

section Discrete

variable [TopologicalSpace K] [DiscreteTopology K]

/-- The oper coordinate of `χ_q` is `q`. -/
@[simp]
theorem sugawaraOperCoordinate_operCentralCharacter (q : K⸨X⸩) :
    sugawaraOperCoordinate h (operCentralCharacter h hs q)
      (continuous_operCentralCharacter h hs q) = q := by
  ext j
  have : (Module.finrank K L : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [coeff_sugawaraOperCoordinate, operCentralCharacter_sugawaraMode,
    show -(-j - 2) - 2 = j by ring]
  field_simp

/-- A continuous character of the critical center is the central character of its oper
coordinate. -/
@[simp]
theorem operCentralCharacter_sugawaraOperCoordinate (χ : Z →ₐ[K] K) (hχ : Continuous χ) :
    operCentralCharacter h hs (sugawaraOperCoordinate h χ hχ) = χ := by
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := (sugawaraOperEquiv h hs).surjective z
  rw [sugawaraOperEquiv_apply, operCentralCharacter_sugawaraOperHom, ← comp_sugawaraOperHom,
    AlgHom.comp_apply]

/-- **The continuous characters of the critical center are the `PGL₂`-opers in canonical form**:
the Laurent series `q` corresponds to `χ_q`, and a character `χ` to its oper coordinate. -/
def operCentralCharacterEquiv : K⸨X⸩ ≃ {χ : Z →ₐ[K] K // Continuous χ} where
  toFun q := ⟨operCentralCharacter h hs q, continuous_operCentralCharacter h hs q⟩
  invFun χ := sugawaraOperCoordinate h χ.val χ.property
  left_inv q := sugawaraOperCoordinate_operCentralCharacter h hs q
  right_inv χ := Subtype.ext (operCentralCharacter_sugawaraOperCoordinate h hs χ.val χ.property)

@[simp]
theorem coe_operCentralCharacterEquiv_apply (q : K⸨X⸩) :
    (operCentralCharacterEquiv h hs q).val = operCentralCharacter h hs q :=
  (rfl)

@[simp]
theorem operCentralCharacterEquiv_symm_apply (χ : {χ : Z →ₐ[K] K // Continuous χ}) :
    (operCentralCharacterEquiv h hs).symm χ = sugawaraOperCoordinate h χ.val χ.property :=
  (rfl)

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
  rw [operCentralCharacter_sugawaraMode, operCentralCharacter_sugawaraMode,
    operCoordChange_homothety_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    LaurentSeries.coeff_rescale]
  have hu : (u : K) ^ 2 * ↑(u ^ (-n - 2)) = (u : K) ^ (-n) := by
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_add₀ u.ne_zero]
    congr 1
    push_cast
    ring
  rw [smul_eq_mul, ← mul_assoc ((u : K) ^ 2), hu]
  ring

end General

/-! ### Comparison with the Feigin--Frenkel isomorphism for `sl₂` -/

open LieAlgebra.SpecialLinear (sl)

variable {K : Type*} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K (sl (Fin 2) K)}
  {hΦ : Φ.lieInvariant (sl (Fin 2) K)} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K (sl (Fin 2) K))

/-- For `sl₂` the central character of the oper with coordinate `q` is the character attached to `q`
by the Feigin--Frenkel isomorphism `TauCeti.CurrentAlgebra.slTwoFeiginFrenkelEquiv`. -/
theorem coe_slTwoCentralCharacterEquiv_eq_operCentralCharacter [TopologicalSpace K]
    [DiscreteTopology K] (q : K⸨X⸩) :
    (slTwoCentralCharacterEquiv (hΦ := hΦ) (hΦs := hΦs) h K q).val =
      operCentralCharacter h (sugawaraCenterHom_slTwo_bijective h).2 q := by
  set χ := slTwoCentralCharacterEquiv (hΦ := hΦ) (hΦs := hΦs) h K q with hχ
  rw [← operCentralCharacter_sugawaraOperCoordinate h (sugawaraCenterHom_slTwo_bijective h).2 χ.val
    χ.property]
  congr 1
  ext j
  have h3 : (Module.finrank K (sl (Fin 2) K) : K) = 3 := by
    rw [finrank_sl, Fintype.card_fin]
    norm_num
  have hj := coeff_slTwoCentralCharacterEquiv_symm h χ j
  rw [hχ, Equiv.symm_apply_apply] at hj
  rw [hj, coeff_sugawaraOperCoordinate, h3, show (6 / 3 : K) = 2 by norm_num, ← smul_eq_mul,
    ← AlgHom.map_smul_of_tower]
  exact congrArg _ (Subtype.ext (slTwoSugawaraMode_eq_two_smul _).symm)

end TauCeti.CurrentAlgebra
