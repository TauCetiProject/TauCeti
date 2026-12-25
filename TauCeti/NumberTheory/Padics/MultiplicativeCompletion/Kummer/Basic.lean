/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.AddCommGroup
public import TauCeti.Data.Nat.Cast.IsUnit
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Basic

/-!
# The limit Kummer map `lim_m Kˣ/(Kˣ)^(p^m) ≃ lim_m H¹(G_K, μ_{p^m})`

Let `K` be a field in which the natural number `p` is invertible, and `G_K` its absolute Galois
group. For each `m` the Kummer isomorphism `Kˣ ⧸ (Kˣ)^(p^m) ≃ H¹(G_K, μ_{p^m})`
(`TauCeti.kummerIso`) identifies the power classes of `K` with the first Galois cohomology of the
`p^m`-th roots of unity. As `m` varies these isomorphisms commute with the transition maps: on
power classes the transition is reduction from level `m + 1` to level `m`, and on cohomology it is
induced by the power map `μ_{p^(m+1)} → μ_{p^m}`, `ζ ↦ ζ ^ p` (`TauCeti.kummerCoeffPow`). This
file passes the Kummer isomorphisms to the inverse limit.

The source is the `p`-adic completion `A(K) = lim_m Kˣ/(Kˣ)^(p^m)` of the multiplicative group
(`TauCeti.padicCompletionUnits`). The target `TauCeti.kummerH1Limit` is the inverse limit
`lim_m H¹(G_K, μ_{p^m})` of the tower of abelian groups `TauCeti.kummerH1Tower` along the power
maps, realized as the subgroup of compatible families in the product of the discrete cohomology
groups. The stages use `TauCeti.ContCohomology.DiscreteH1`, avoiding the pointwise quotient
topology inherited by the bare algebraic `H1` carrier.
The **limit Kummer map** `TauCeti.padicKummerMap` is the Kummer class map in every coordinate; it
is injective and surjective because every finite-level Kummer map is, and the two transition maps
correspond. No finiteness of the power-class groups is assumed, and the source is the completion
of `Kˣ`, not the algebraic tensor product `Kˣ ⊗ ℤ_p`.

For `p` prime, both sides are `ℤ_p`-modules: on `A(K)` this is
`TauCeti.padicCompletionUnitsPadicModule`, and on `lim_m H¹(G_K, μ_{p^m})` a `p`-adic integer
acts at level `m` through its residue modulo `p^m`, which is well defined since `p^m` kills
`H¹(G_K, μ_{p^m})`. The limit Kummer map is `ℤ_p`-linear, so it is a `ℤ_p`-linear isomorphism
`TauCeti.padicKummerEquiv`.

This is the algebraic part of the `p`-adic Kummer identification
`H¹(G_K, ℤ_p(1)) ≃ lim_m Kˣ/(Kˣ)^(p^m)`: what remains there is the passage from continuous
cohomology of `ℤ_p(1) = lim_m μ_{p^m}` to the inverse limit of the finite-level groups.

## Main definitions

* `TauCeti.kummerH1Transition`: the transition `H¹(G_K, μ_{p^(m+1)}) → H¹(G_K, μ_{p^m})` induced
  by the power map on roots of unity.
* `TauCeti.kummerH1Tower`: the tower `H¹(G_K, μ₁) ← H¹(G_K, μ_p) ← ⋯` of abelian groups.
* `TauCeti.kummerH1Limit`: the inverse limit `lim_m H¹(G_K, μ_{p^m})`, with its intrinsic
  `ℤ_p`-module structure `TauCeti.kummerH1LimitPadicModule` for `p` prime.
* `TauCeti.padicKummerMap`: the limit Kummer map `A(K) → lim_m H¹(G_K, μ_{p^m})`.
* `TauCeti.padicKummerEquiv`: the limit Kummer map as a `ℤ_p`-linear isomorphism.

## Main results

* `TauCeti.discreteH1Equiv_kummerH1Transition`: the transition maps are induced by the
  power maps on coefficients.
* `TauCeti.kummerH1Transition_kummerMap`: the transition maps change the level of Kummer
  classes.
* `TauCeti.padicKummerMap_apply_of_eq`: the coordinates of the limit Kummer map are Kummer
  classes.
* `TauCeti.padicKummerMap_padicCompletionUnitsOf_val_eq_zero_iff`: the `m`-th coordinate of the
  limit Kummer class of a unit vanishes exactly when the unit is a `p^m`-th power.
* `TauCeti.padicKummerMap_injective`, `TauCeti.padicKummerMap_surjective`: the limit Kummer map
  is bijective.
* `TauCeti.padicKummerMap_smul`: the limit Kummer map is `ℤ_p`-linear.
* `TauCeti.padicKummerEquiv_symm_apply_of_eq`: the coordinates of the inverse of the limit
  Kummer isomorphism are power classes.

## References

* K. Rubin, *Euler Systems*, Chapter I, §2, Example 2.1, and Appendix B, Proposition B.2.3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1).
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable (p : ℕ) (K : Type*) [Field K]

/-! ### The inverse system `H¹(G_K, μ_{p^m})` -/

/-- **The transition map** `H¹(G_K, μ_{p^(m+1)}) → H¹(G_K, μ_{p^m})`, induced by the power map
`μ_{p^(m+1)} → μ_{p^m}`, `ζ ↦ ζ ^ p`, on coefficients. On Kummer classes it is the change of level
(`TauCeti.kummerH1Transition_kummerMap`). -/
def kummerH1Transition (m : ℕ) :
    DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1))) →+
      DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)) :=
  (discreteH1Equiv _ _).symm.toAddMonoidHom.comp
    ((explicitCoeff1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1)))
      (kummerCoeffPow K (pow_dvd_pow p m.le_succ)) continuous_of_discreteTopology).comp
        (discreteH1Equiv _ _).toAddMonoidHom)

/-- **The tower** `H¹(G_K, μ₁) ← H¹(G_K, μ_p) ← ⋯` of abelian groups, along the transition
maps `TauCeti.kummerH1Transition`. -/
abbrev kummerH1Tower : CompactCoefficients.Tower where
  obj m := DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m))
  map := kummerH1Transition p K

/-- **The inverse limit** `lim_m H¹(G_K, μ_{p^m})` of the tower `TauCeti.kummerH1Tower`, realized
as the subgroup of compatible families in the product of the `DiscreteH1` groups. -/
abbrev kummerH1Limit :
    AddSubgroup (∀ m : ℕ, DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m))) :=
  (kummerH1Tower p K).lim

/-- The transition map `TauCeti.kummerH1Transition` is the map induced on `H¹` by the power map
`TauCeti.kummerCoeffPow` on coefficients. -/
@[simp]
theorem discreteH1Equiv_kummerH1Transition (m : ℕ)
    (x : DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1)))) :
    discreteH1Equiv _ _ (kummerH1Transition p K m x) =
      explicitCoeff1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1)))
        (kummerCoeffPow K (pow_dvd_pow p m.le_succ)) continuous_of_discreteTopology
          (discreteH1Equiv _ _ x) := by
  simp only [AddMonoidHom.comp_apply, kummerH1Transition, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, AddEquiv.apply_symm_apply]

variable {p K}

/-- The transition map sends the Kummer class of a unit at level `m + 1` to its Kummer class at
level `m`. -/
theorem kummerH1Transition_kummerMap (hp : IsUnit (p : K)) (m : ℕ) (a : Kˣ) :
    kummerH1Transition p K m
        ((discreteH1Equiv _ _).symm
          (Multiplicative.toAdd (kummerMap K (p ^ (m + 1)) (hp.natCast_pow (m + 1)) a))) =
      (discreteH1Equiv _ _).symm
        (Multiplicative.toAdd (kummerMap K (p ^ m) (hp.natCast_pow m) a)) := by
  apply (discreteH1Equiv _ _).injective
  simp only [discreteH1Equiv_kummerH1Transition, AddEquiv.apply_symm_apply]
  exact explicitCoeff1_kummerCoeffPow_kummerMap _ _ a

/-! ### The limit Kummer map -/

/-- The Kummer isomorphism `TauCeti.kummerIso` at level `p^m` on the coordinate
`Kˣ ⧸ (Kˣ)^(p^m)` of `A(K)`, whose denominator is spelled as the range of the power map rather
than as `TauCeti.powerSubgroup`, with the discrete cohomology carrier. -/
private def kummerCoord (hp : IsUnit (p : K)) (m : ℕ) :
    (Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range) ≃*
      Multiplicative (DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m))) :=
  (QuotientGroup.quotientMulEquivOfEq
      (powerSubgroup_eq_range_powMonoidHom Kˣ (p ^ m)).symm).trans
    ((kummerIso K (p ^ m) (hp.natCast_pow m)).trans
      (discreteH1Equiv _ _).symm.toMultiplicative)

private theorem kummerCoord_mk (hp : IsUnit (p : K)) (m : ℕ) (a : Kˣ) :
    kummerCoord hp m (a : Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range) =
      Multiplicative.ofAdd ((discreteH1Equiv _ _).symm
        (Multiplicative.toAdd (kummerMap K (p ^ m) (hp.natCast_pow m) a))) := by
  simp only [kummerCoord, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    kummerIso_mk, AddEquiv.toMultiplicative_apply_apply]

/-- The Kummer class maps commute with the transition maps of the two inverse systems. -/
private theorem kummerH1Transition_kummerCoord (hp : IsUnit (p : K)) (m : ℕ)
    (x : Kˣ ⧸ (powMonoidHom (p ^ (m + 1)) : Kˣ →* Kˣ).range) :
    kummerH1Transition p K m (Multiplicative.toAdd (kummerCoord hp (m + 1) x)) =
      Multiplicative.toAdd (kummerCoord hp m (padicCompletionTransition p K m x)) := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [kummerCoord_mk, padicCompletionTransition_mk, kummerCoord_mk]
    simpa only [toAdd_ofAdd] using kummerH1Transition_kummerMap hp m a

variable (p K)

/-- **The limit Kummer map** `A(K) = lim_m Kˣ/(Kˣ)^(p^m) → lim_m H¹(G_K, μ_{p^m})`, for `p`
invertible in `K`: the Kummer class map `TauCeti.kummerClassMap` in every coordinate
(`TauCeti.padicKummerMap_apply_of_eq`). It is bijective (`TauCeti.padicKummerMap_injective`,
`TauCeti.padicKummerMap_surjective`). -/
def padicKummerMap (hp : IsUnit (p : K)) :
    Additive (padicCompletionUnits p K) →+ kummerH1Limit p K :=
  (kummerH1Tower p K).limLift
    (fun m ↦ MonoidHom.toAdditiveLeft ((kummerCoord hp m).toMonoidHom.comp
      ((Pi.evalMonoidHom _ m).comp (padicCompletionUnits p K).subtype)))
    fun m x ↦ by
      simp only [MonoidHom.coe_toAdditiveLeft, Function.comp_apply, MonoidHom.coe_comp,
        MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Pi.evalMonoidHom_apply]
      rw [kummerH1Transition_kummerCoord hp m,
        (mem_padicCompletionUnits_iff p K x.toMul.val).1 x.toMul.property m]

variable {p K}

/-- The `m`-th coordinate of the limit Kummer map is the Kummer isomorphism at level `p^m`. -/
private theorem padicKummerMap_apply (hp : IsUnit (p : K))
    (x : Additive (padicCompletionUnits p K)) (m : ℕ) :
    (padicKummerMap p K hp x).val m = Multiplicative.toAdd (kummerCoord hp m (x.toMul.val m)) := by
  simp only [padicKummerMap, CompactCoefficients.Tower.coe_limLift_apply,
    MonoidHom.coe_toAdditiveLeft, Function.comp_apply, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Pi.evalMonoidHom_apply]

/-- **The coordinates of the limit Kummer map.** If the `m`-th coordinate of `x ∈ A(K)` is the
power class of `a ∈ Kˣ`, the `m`-th coordinate of its image is the Kummer class of `a` in
`H¹(G_K, μ_{p^m})`. -/
theorem padicKummerMap_apply_of_eq (hp : IsUnit (p : K))
    {x : Additive (padicCompletionUnits p K)} {m : ℕ} {a : Kˣ} (h : x.toMul.val m = a) :
    (padicKummerMap p K hp x).val m =
      (discreteH1Equiv _ _).symm
        (Multiplicative.toAdd (kummerMap K (p ^ m) (hp.natCast_pow m) a)) := by
  rw [padicKummerMap_apply, h, kummerCoord_mk, toAdd_ofAdd]

/-- Two Kummer families agree at a given level exactly when their power-class coordinates
agree there. -/
@[simp]
theorem padicKummerMap_apply_eq_iff (hp : IsUnit (p : K))
    (x y : Additive (padicCompletionUnits p K)) (m : ℕ) :
    (padicKummerMap p K hp x).val m = (padicKummerMap p K hp y).val m ↔
      x.toMul.val m = y.toMul.val m := by
  rw [padicKummerMap_apply, padicKummerMap_apply]
  exact Multiplicative.toAdd.injective.eq_iff.trans (kummerCoord hp m).injective.eq_iff

/-- The limit Kummer map sends the class of a unit `a ∈ Kˣ` in `A(K)` to the family of its Kummer
classes in `H¹(G_K, μ_{p^m})`. -/
@[simp]
theorem padicKummerMap_padicCompletionUnitsOf (hp : IsUnit (p : K)) (a : Kˣ) (m : ℕ) :
    (padicKummerMap p K hp (Additive.ofMul (padicCompletionUnitsOf p K a))).val m =
      (discreteH1Equiv _ _).symm
        (Multiplicative.toAdd (kummerMap K (p ^ m) (hp.natCast_pow m) a)) :=
  padicKummerMap_apply_of_eq hp (by
    rw [toMul_ofMul, padicCompletionUnitsOf_apply, QuotientGroup.mk'_apply])

/-- The `m`-th coordinate of the limit Kummer class of a unit `a ∈ Kˣ` vanishes exactly when `a` is
a `p^m`-th power in `K`. -/
theorem padicKummerMap_padicCompletionUnitsOf_val_eq_zero_iff (hp : IsUnit (p : K)) (a : Kˣ)
    (m : ℕ) :
    (padicKummerMap p K hp (Additive.ofMul (padicCompletionUnitsOf p K a))).val m = 0 ↔
      ∃ y : K, y ^ p ^ m = a := by
  rw [padicKummerMap_padicCompletionUnitsOf, AddEquivClass.map_eq_zero_iff, toAdd_eq_zero,
    kummerMap_eq_one_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, by rw [← Units.val_pow_eq_pow_val, hb]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero m (by rintro rfl; simp at hp))] at hy
    exact a.ne_zero hy.symm
  exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩

/-- **The limit Kummer map is injective.** -/
theorem padicKummerMap_injective (hp : IsUnit (p : K)) :
    Function.Injective (padicKummerMap p K hp) := fun x y h ↦ by
  refine Additive.toMul.injective (Subtype.ext (funext fun m ↦ ?_))
  exact (kummerCoord hp m).injective (Multiplicative.toAdd.injective (by
    rw [← padicKummerMap_apply hp x m, ← padicKummerMap_apply hp y m, h]))

/-- **The limit Kummer map is surjective.** -/
theorem padicKummerMap_surjective (hp : IsUnit (p : K)) :
    Function.Surjective (padicKummerMap p K hp) := by
  intro y
  -- Take preimages of the coordinates under the Kummer isomorphisms; they form a compatible
  -- family because the Kummer isomorphisms commute with the transition maps and are injective.
  choose x hx using fun m ↦ (kummerCoord hp m).surjective (Multiplicative.ofAdd (y.val m))
  have hcompat : x ∈ padicCompletionUnits p K := by
    rw [mem_padicCompletionUnits_iff]
    intro m
    refine (kummerCoord hp m).injective (Multiplicative.toAdd.injective ?_)
    rw [← kummerH1Transition_kummerCoord hp m, hx, hx, toAdd_ofAdd, toAdd_ofAdd]
    exact (kummerH1Tower p K).mem_lim.1 y.property m
  refine ⟨Additive.ofMul ⟨x, hcompat⟩, ?_⟩
  ext m
  rw [padicKummerMap_apply, toMul_ofMul, hx m, toAdd_ofAdd]

/-- **The limit Kummer map is bijective.** -/
theorem padicKummerMap_bijective (hp : IsUnit (p : K)) :
    Function.Bijective (padicKummerMap p K hp) :=
  ⟨padicKummerMap_injective hp, padicKummerMap_surjective hp⟩

/-! ### The `ℤ_p`-module structure -/

section PadicModule

variable [Fact p.Prime]

variable (p K)

/-- **The intrinsic `ℤ_p`-module structure on `lim_m H¹(G_K, μ_{p^m})`**, in which a `p`-adic
integer acts at level `m` through its residue modulo `p^m` (`TauCeti.kummerH1Limit_smul_apply`);
this is well defined since `p^m` kills `H¹(G_K, μ_{p^m})`. -/
instance kummerH1LimitPadicModule : Module ℤ_[p] (kummerH1Limit p K) :=
  (kummerH1Tower p K).limPadicModule p fun _ ↦ nsmul_discreteH1_kummerCoeff_eq_zero

variable {p K}

/-- Scalar multiplication on the inverse limit is multiplication by the residue modulo `p^m` in
the `m`-th coordinate. -/
@[simp]
theorem kummerH1Limit_smul_apply (a : ℤ_[p]) (y : kummerH1Limit p K) (m : ℕ) :
    (a • y).val m = a.appr m • y.val m :=
  (kummerH1Tower p K).coe_limPadicModule_smul_apply p
    (fun _ ↦ nsmul_discreteH1_kummerCoeff_eq_zero) a y m

/-- **The limit Kummer map is `ℤ_p`-linear.** -/
theorem padicKummerMap_smul (hp : IsUnit (p : K)) (a : ℤ_[p])
    (x : Additive (padicCompletionUnits p K)) :
    padicKummerMap p K hp (a • x) = a • padicKummerMap p K hp x := by
  ext m
  rw [padicKummerMap_apply, padicCompletionUnits_smul_apply, map_pow, toAdd_pow,
    kummerH1Limit_smul_apply, padicKummerMap_apply]

variable (p K)

/-- **The limit Kummer isomorphism** `lim_m Kˣ/(Kˣ)^(p^m) ≃ lim_m H¹(G_K, μ_{p^m})` of
`ℤ_p`-modules, for a prime `p` invertible in `K`. -/
def padicKummerEquiv (hp : IsUnit (p : K)) :
    Additive (padicCompletionUnits p K) ≃ₗ[ℤ_[p]] kummerH1Limit p K :=
  LinearEquiv.ofBijective
    { toFun := padicKummerMap p K hp
      map_add' := map_add _
      map_smul' := padicKummerMap_smul hp }
    (padicKummerMap_bijective hp)

variable {p K}

/-- The limit Kummer isomorphism is the limit Kummer map. -/
@[simp]
theorem padicKummerEquiv_apply (hp : IsUnit (p : K)) (x : Additive (padicCompletionUnits p K)) :
    padicKummerEquiv p K hp x = padicKummerMap p K hp x :=
  (rfl)

/-- **The coordinates of the inverse limit Kummer isomorphism.** If the `m`-th coordinate of
`y ∈ lim_m H¹(G_K, μ_{p^m})` is the Kummer class of `a ∈ Kˣ`, the `m`-th coordinate of its
preimage in `A(K)` is the power class of `a`. -/
theorem padicKummerEquiv_symm_apply_of_eq (hp : IsUnit (p : K)) {y : kummerH1Limit p K}
    {m : ℕ} {a : Kˣ}
    (h : (discreteH1Equiv _ _).symm
      (Multiplicative.toAdd (kummerMap K (p ^ m) (hp.natCast_pow m) a)) = y.val m) :
    ((padicKummerEquiv p K hp).symm y).toMul.val m = a := by
  refine (kummerCoord hp m).injective (Multiplicative.toAdd.injective ?_)
  rw [← padicKummerMap_apply, ← padicKummerEquiv_apply, LinearEquiv.apply_symm_apply,
    kummerCoord_mk, toAdd_ofAdd, h]

end PadicModule

end TauCeti
