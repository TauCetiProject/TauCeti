/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.Algebra.GroupWithZero.Units.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.FieldTheory.GaloisCohomology.Units.CoeffMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ConnectingMapComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The Kummer map `Kˣ → H¹(G_K, μₙ)` and the Kummer isomorphism

Let `K` be a field, `Kˢ` a separable closure, `G_K = AbsoluteGaloisGroup K`, and `n` a natural
number invertible in `K`. The Kummer sequence

```text
1 ⟶ μₙ ⟶ (Kˢ)ˣ ⟶ (Kˢ)ˣ ⟶ 1
```

of discrete `G_K`-modules is `TauCeti.kummerShortExact`; its degree-zero connecting map, read
through the identification `TauCeti.baseUnitsEquivInvariants` of `H⁰(G_K, (Kˢ)ˣ)` with `Kˣ`, is
the **Kummer map** `Kˣ → H¹(G_K, μₙ)`. This file constructs it, computes it on cocycles, identifies
its kernel, and proves that it induces the Kummer isomorphism `Kˣ ⧸ (Kˣ)ⁿ ≃ H¹(G_K, μₙ)`.

The computation is the classical one. Choose an `n`th root `α ∈ (Kˢ)ˣ` of `a ∈ Kˣ`; then
`g ↦ g α / α` takes values in `μₙ`, because raising it to the `n` gives `g a / a = 1`, and it is a
continuous `1`-cocycle, because its image in `(Kˢ)ˣ` is the coboundary `d⁰ α`. Its class is the
Kummer class of `a`. The class does not depend on the choice of root: two roots differ by an
element `ζ` of `μₙ`, and the two cocycles differ by the coboundary `d⁰ ζ`. That independence is
proved directly, with no hypothesis on `n`, so it is available for any `a` that happens to have a
root.

The kernel is `(Kˣ)ⁿ`. This is exactness of the long exact sequence at `H⁰(G_K, (Kˢ)ˣ)` —
`explicitLongExact_H0C` — together with the commuting square
`TauCeti.explicitCoeff0_baseUnitsEquivInvariants`, which says that the `n`th power map on the
invariants of `(Kˢ)ˣ` is the `n`th power map of `Kˣ`. So the Kummer map descends to an
**injection** of the power-class group `Kˣ ⧸ (Kˣ)ⁿ` into `H¹(G_K, μₙ)`.

The Kummer map is **surjective**. This is exactness of the same sequence at `H¹(G_K, μₙ)` —
`explicitLongExact_H1A` — together with Hilbert 90, `H¹(G_K, (Kˢ)ˣ) = 0`
(`TauCeti.subsingleton_H1_unitsCoeff`): every class of `H¹(G_K, μₙ)` dies in `H¹(G_K, (Kˢ)ˣ)` and so
is a connecting image. Injectivity on power classes and surjectivity together give the **Kummer
isomorphism** `TauCeti.kummerIso`.

The Kummer isomorphism is **natural in the field** for restriction. A `K`-embedding
`σ : L →ₐ[K] Kˢ` identifies `Lˢ` with `Kˢ` and `G_L` with the subgroup of `G_K` fixing `σ(L)`;
restricting the Kummer cocycle `g ↦ g α / α` of `a ∈ Kˣ` to that subgroup and transporting it to
`G_L` gives the Kummer cocycle of the image of `a` in `Lˣ`, with the transported root. So
restriction on `H¹(·, μₙ)` corresponds to the map `Kˣ ⧸ (Kˣ)ⁿ → Lˣ ⧸ (Lˣ)ⁿ` of power classes. No
finiteness of `L/K` is used.

For a **finite** `L/K` the subgroup fixing `σ(L)` is open of index `[L : K]`, so it carries a
corestriction, and the second square of the functoriality says that corestriction
`H¹(G_L, μₙ) → H¹(G_K, μₙ)` corresponds to the norm `Lˣ ⧸ (Lˣ)ⁿ → Kˣ ⧸ (Kˣ)ⁿ`. In degree zero,
corestriction on the invariant `σ b` of the fixing subgroup is the product of the conjugates of
`σ b`, that is `N_{L/K} b`.

## Main definitions

* `TauCeti.kummerCocycle`: the cocycle `g ↦ g α / α` attached to a choice of `n`th root, and
  `TauCeti.kummerCocycleClass` its class in `H¹(G_K, μₙ)`.
* `TauCeti.kummerMap`: the multiplicative Kummer map
  `Kˣ →* Multiplicative (H¹(G_K, μₙ))`.
* `TauCeti.kummerClassMap`: the induced map on the power classes `Kˣ ⧸ (Kˣ)ⁿ`.
* `TauCeti.kummerIso`: the Kummer isomorphism `Kˣ ⧸ (Kˣ)ⁿ ≃* H¹(G_K, μₙ)`.
* `TauCeti.kummerIsoTransport`: the Kummer isomorphism after an equivariant identification of
  the roots of unity with another discrete coefficient module.
* `TauCeti.kummerCoeffPow`: the power map `μₙ → μₘ`, `ζ ↦ ζ ^ (n / m)`, for `m ∣ n`.
* `TauCeti.kummerRes`: restriction `H¹(G_K, μₙ) → H¹(G_L, μₙ)` along a `K`-embedding
  `σ : L →ₐ[K] Kˢ`, with its coefficient identification `TauCeti.kummerCoeffMap`.
* `TauCeti.kummerCoeffBaseChange`: transport of roots-of-unity coefficients along an embedding
  of separable closures over an arbitrary field extension.
* `TauCeti.kummerCor`: corestriction `H¹(G_L, μₙ) → H¹(G_K, μₙ)` along a `K`-embedding of a
  finite extension, with its coefficient identifications `TauCeti.kummerCoeffMapSymm` and
  `TauCeti.unitsCoeffMapSymm` (`TauCeti.FieldTheory.GaloisCohomology.Units.CoeffMap`).

## Main results

* `TauCeti.kummerCocycle_mem_Z1`: `g ↦ g α / α` is a continuous `1`-cocycle.
* `TauCeti.kummerCocycleClass_def`: the cocycle class is the class of its named cocycle.
* `TauCeti.kummerCocycleClass_congr`: independence of the choice of `n`th root.
* `TauCeti.kummerMap_eq_kummerCocycleClass`: the Kummer class of `a` is the class of
  `g ↦ g α / α`.
* `TauCeti.ker_kummerMap`: the kernel of the Kummer map is `(Kˣ)ⁿ`, with
  `TauCeti.kummerMap_eq_one_iff` the pointwise form.
* `TauCeti.kummerClassMap_injective`: `Kˣ ⧸ (Kˣ)ⁿ` injects into `H¹(G_K, μₙ)`.
* `TauCeti.kummerMap_surjective`: every class of `H¹(G_K, μₙ)` is a Kummer class.
* `TauCeti.exists_smul_sub_eq_kummerCoeffIncl_of_isClosed`: a continuous cocycle with values in `μₙ`
  on a closed subgroup of `G_K` is `g ↦ g γ / γ` for some `γ ∈ (Kˢ)ˣ`.
* `TauCeti.finite_H1_kummerCoeff`: `H¹(G_K, μₙ)` is finite when `Kˣ ⧸ (Kˣ)ⁿ` is.
* `TauCeti.nsmul_H1_kummerCoeff_eq_zero`: `n` kills `H¹(G_K, μₙ)`.
* `TauCeti.finite_H1_of_isPrimitiveRoot_of_natCard_eq`: the same for every cyclic trivial module of
  order `n` over a group isomorphic to `G_K`, when `K` contains the `n`th roots of unity.
* `TauCeti.kummerCoeffPow_eq_kummerCoeffPow_iff`: two elements have the same image under the power
  map `μₙ → μₘ` exactly when their `n / m`-th powers agree.
* `AlgHom.kummerCoeffBaseChange_bijective`: for `n ≠ 0`, transport along an embedding `Kˢ → Lˢ` is
  an isomorphism `μₙ(Kˢ) → μₙ(Lˢ)`.
* `TauCeti.kummerCoeffPow_surjective`: the power map `μₙ → μₘ` is surjective when
  `n ≠ 0`.
* `TauCeti.explicitCoeff1_kummerCoeffPow_kummerMap`: the power map `μₙ → μₘ` sends the Kummer
  class of `a` at level `n` to its Kummer class at level `m`, and
  `TauCeti.explicitCoeff1_kummerCoeffPow_surjective`: it is surjective on `H¹` when `n` is
  invertible in `K`.
* `TauCeti.explicitCoeff2_kummerCoeffInclHom_kummerCoeffPow`: on `H²` with values in the units, the
  power map `μₙ → μₘ` is multiplication by `n / m`.
* `TauCeti.explicitIso_kummerMap`: the explicit and canonical Kummer maps agree under the
  degree-one comparison isomorphism.
* `TauCeti.resMap_kummerCoeffPow_kummerMapCanonical`,
  `TauCeti.resMap_kummerCoeffBaseChange_kummerMapCanonical`: the canonical Kummer map is compatible
  with the power maps `μₙ → μₘ` and with pullback along field extensions. Both are read off from the
  explicit Kummer classes by `TauCeti.resMap_kummerMapCanonical_eq_iff`.
* `TauCeti.explicitMap1_kummerMap`: pullback along an arbitrary field extension carries the
  Kummer class of a unit to the Kummer class of its image, and `TauCeti.explicitMap1_kummerIso` is
  the same statement on power classes.
* `TauCeti.kummerIso_res`: the Kummer isomorphism is natural for restriction along a field
  extension, restriction corresponding to the map of power classes `Kˣ ⧸ (Kˣ)ⁿ → Lˣ ⧸ (Lˣ)ⁿ`;
  `TauCeti.kummerRes_kummerMap` is the same statement on units.
* `TauCeti.explicitCor0_embeddedUnitsInvariants`: degree-zero corestriction on the invariants of
  `(Kˢ)ˣ` is the norm of `L/K`.
* `TauCeti.kummerIso_norm`: for a finite `L/K`, corestriction corresponds to the map of power
  classes `Lˣ ⧸ (Lˣ)ⁿ → Kˣ ⧸ (Kˣ)ⁿ` induced by the norm; `TauCeti.kummerCor_kummerMap` is the
  same statement on units.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1) and the
  display following it.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

universe u

variable {K : Type*} [Field K] {n : ℕ}

/-! ### The cocycle attached to an `n`th root

Nothing in this section needs `n` to be invertible in `K`: the input is a chosen `n`th root of the
given unit, and invertibility of `n` is only what produces one. -/

variable {a : Kˣ} {α β : (SeparableClosure K)ˣ}

/-- **The Kummer cocycle** `g ↦ g α / α` of a unit `a` of `K` and a choice of `n`th root `α` of
`a` in `Kˢ`. Its class is the Kummer class of `a` (`TauCeti.kummerMap_eq_kummerCocycleClass`) and
is independent of the choice of `α` (`TauCeti.kummerCocycleClass_congr`). -/
def kummerCocycle (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    AbsoluteGaloisGroup K → KummerCoeff K n :=
  fun g => Additive.ofMul ⟨g • α * α⁻¹, smul_mul_inv_mem_rootsOfUnity hα g⟩

@[simp]
theorem toMul_kummerCocycle
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (g : AbsoluteGaloisGroup K) :
    ((kummerCocycle hα g).toMul : (SeparableClosure K)ˣ) = g • α * α⁻¹ :=
  (rfl)

/-- The coefficient inclusion of the Kummer cocycle is the coboundary ratio `g • α - α` in the
units of `Kˢ`. -/
theorem kummerCoeffIncl_kummerCocycle
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (g : AbsoluteGaloisGroup K) :
    kummerCoeffIncl K n (kummerCocycle hα g) =
      g • (Additive.ofMul α : UnitsCoeff K) - Additive.ofMul α :=
  Additive.toMul.injective <| by
    rw [toMul_kummerCoeffIncl, toMul_kummerCocycle, toMul_sub, Additive.toMul_smul,
      toMul_ofMul, div_eq_mul_inv]

/-- **The Kummer cocycle vanishes exactly at the automorphisms fixing the chosen root.** -/
@[simp]
theorem kummerCocycle_eq_zero_iff
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (g : AbsoluteGaloisGroup K) : kummerCocycle hα g = 0 ↔ g • α = α := by
  rw [← toMul_eq_one, ← OneMemClass.coe_eq_one, toMul_kummerCocycle, mul_inv_eq_one]

/-- **The defining property of the Kummer cocycle in `Kˢ`**: its value `ζ` at `g` satisfies
`ζ * α = g α`. -/
theorem coe_toMul_kummerCocycle_mul
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (g : AbsoluteGaloisGroup K) :
    (((kummerCocycle hα g).toMul : (SeparableClosure K)ˣ) : SeparableClosure K) * α = g α := by
  rw [toMul_kummerCocycle, ← Units.val_mul, inv_mul_cancel_right, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_ofClass]

/-- **The Kummer ratio `g ↦ g α / α` is a continuous `1`-cocycle** with values in `μₙ`. -/
theorem kummerCocycle_mem_Z1
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    kummerCocycle hα ∈ Z1 (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
  ContCohomology.mem_Z1_of_injective_comp_eq_d0 (kummerCoeffIncl_injective K n)
    (kummerCoeffIncl_equivariant K n) (kummerCoeffIncl_kummerCocycle hα)

/-- The class in `H¹(G_K, μₙ)` of the Kummer cocycle of a chosen `n`th root. -/
def kummerCocycleClass
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    H1 (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
  H1pi (AbsoluteGaloisGroup K) (KummerCoeff K n) ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩

-- Not `@[simp]`: `kummerCocycleClass` is the intended normal form, and this lemma unfolds it.
/-- **The defining equation of `TauCeti.kummerCocycleClass`**: it is the class in `H¹`
represented by the cocycle `TauCeti.kummerCocycle`. -/
theorem kummerCocycleClass_def
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    kummerCocycleClass hα =
      H1pi (AbsoluteGaloisGroup K) (KummerCoeff K n)
        ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩ :=
  (rfl)

/-- **The Kummer class is independent of the chosen `n`th root.** Two `n`th roots of the same `a`
differ by an element `ζ` of `μₙ`, and `g (α ζ) / (α ζ) = (g α / α) · (g ζ / ζ)` differs from
`g α / α` by the coboundary of `ζ`. -/
theorem kummerCocycleClass_congr
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a)
    (hβ : β ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    kummerCocycleClass hα = kummerCocycleClass hβ := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : KummerCoeff K n,
      kummerCoeffIncl K n ζ = (Additive.ofMul β : UnitsCoeff K) - Additive.ofMul α := by
    refine ⟨Additive.ofMul ⟨α⁻¹ * β, ?_⟩, Additive.toMul.injective ?_⟩
    · rw [mem_rootsOfUnity, mul_pow, inv_pow, hα, hβ, inv_mul_cancel]
    · rw [toMul_kummerCoeffIncl, toMul_sub, toMul_ofMul, toMul_ofMul, toMul_ofMul,
        div_eq_mul_inv, mul_comm β α⁻¹]
  have key : kummerCocycle hβ - kummerCocycle hα =
      d0 (AbsoluteGaloisGroup K) (KummerCoeff K n) ζ := by
    funext g
    refine kummerCoeffIncl_injective K n ?_
    rw [Pi.sub_apply, map_sub, kummerCoeffIncl_kummerCocycle, kummerCoeffIncl_kummerCocycle,
      map_d0_apply _ (kummerCoeffIncl_equivariant K n), hζ, d0_apply, smul_sub]
    abel
  have hB : kummerCocycle hβ - kummerCocycle hα ∈
      B1 (AbsoluteGaloisGroup K) (KummerCoeff K n) := by
    rw [key]
    exact d0_mem_B1 ζ
  rw [kummerCocycleClass_def, kummerCocycleClass_def]
  exact ((H1pi_eq_iff (f := ⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩)
    (f' := ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩)).2 hB).symm

/-! ### The Kummer map and its kernel -/

variable (K n)

/-- The additive shape of the Kummer connecting homomorphism. This is an implementation detail
of `TauCeti.kummerMap`, whose public evaluation lemma `TauCeti.kummerMap_apply` states the same
equation in terms of `explicitDelta0`. -/
private def kummerMapAdd (hn : IsUnit (n : K)) :
    Additive Kˣ →+ H1 (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
  (kummerShortExact K n hn).explicitDelta0.comp (baseUnitsEquivInvariants K).toAddMonoidHom

/-- The defining equation of the implementation helper `kummerMapAdd`. -/
private theorem kummerMapAdd_apply (hn : IsUnit (n : K)) (c : Additive Kˣ) :
    kummerMapAdd K n hn c =
      (kummerShortExact K n hn).explicitDelta0 (baseUnitsEquivInvariants K c) :=
  (rfl)

/-- **The Kummer map** `Kˣ →* Multiplicative (H¹(G_K, μₙ))`: the degree-zero connecting
homomorphism of the Kummer sequence, written multiplicatively on the units of `K`. -/
def kummerMap (hn : IsUnit (n : K)) :
    Kˣ →* Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :=
  (kummerMapAdd K n hn).toMultiplicativeRight

/-- **The Kummer map is the degree-zero connecting homomorphism** of the Kummer sequence, read on
the unit `a` through the identification of `Kˣ` with the invariants of `(Kˢ)ˣ`. -/
@[simp]
theorem kummerMap_apply (hn : IsUnit (n : K)) (a : Kˣ) :
    kummerMap K n hn a =
      Multiplicative.ofAdd ((kummerShortExact K n hn).explicitDelta0
        (baseUnitsEquivInvariants K (Additive.ofMul a))) :=
  AddMonoidHom.toMultiplicativeRight_apply_apply (kummerMapAdd K n hn) a

variable {K n}

/-- **Every unit of `K` has an `n`th root in `Kˢ`** when `n` is invertible in `K`; this is
`TauCeti.unitsCoeffPow_surjective` read on units. -/
theorem exists_pow_eq_units_map (hn : IsUnit (n : K)) (a : Kˣ) :
    ∃ α : (SeparableClosure K)ˣ,
      α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a := by
  obtain ⟨x, hx⟩ := unitsCoeffPow_surjective K n hn
    (Additive.ofMul (Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a))
  refine ⟨x.toMul, ?_⟩
  rw [← toMul_unitsCoeffPow, hx, toMul_ofMul]

/-- **The Kummer class of `a` is represented by `g ↦ g α / α`**, for any `n`th root `α` of `a` in
`Kˢ` (NSW (6.2.1)). Together with `TauCeti.exists_pow_eq_units_map` this computes the Kummer map
on every unit. -/
theorem kummerMap_eq_kummerCocycleClass (hn : IsUnit (n : K))
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    Multiplicative.toAdd (kummerMap K n hn a) = kummerCocycleClass hα := by
  rw [kummerMap_apply, toAdd_ofAdd]
  refine (kummerShortExact K n hn).explicitDelta0_apply _
    (b := (Additive.ofMul α : UnitsCoeff K)) (Additive.toMul.injective ?_) fun g => ?_
  · rw [kummerShortExact_proj, toMul_unitsCoeffPow, toMul_ofMul,
      toMul_coe_baseUnitsEquivInvariants, toMul_ofMul, hα]
  · rw [kummerShortExact_incl]
    exact kummerCoeffIncl_kummerCocycle hα g

/-- **The `n`th power map on invariants is the `n`th power map of `Kˣ`.** This is the commuting
square that turns exactness of the long exact sequence at `H⁰(G_K, (Kˢ)ˣ)` into the computation of
the kernel of the Kummer map. -/
theorem explicitCoeff0_baseUnitsEquivInvariants (hn : IsUnit (n : K)) (c : Additive Kˣ) :
    explicitCoeff0 (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (kummerShortExact K n hn).projDistribMulActionHom (baseUnitsEquivInvariants K c) =
      baseUnitsEquivInvariants K (Additive.ofMul (c.toMul ^ n)) :=
  Subtype.ext <| Additive.toMul.injective <| by
    rw [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
      kummerShortExact_proj,
      toMul_unitsCoeffPow, toMul_coe_baseUnitsEquivInvariants,
      toMul_coe_baseUnitsEquivInvariants, toMul_ofMul, map_pow]

/-- The additive form of `TauCeti.ker_kummerMap`. Exactness at `H⁰(G_K, (Kˢ)ˣ)` says the kernel
of `δ⁰` is the image of the `n`th power map on invariants, and
`TauCeti.explicitCoeff0_baseUnitsEquivInvariants` reads that image off in `Kˣ`. -/
private theorem ker_kummerMapAdd (hn : IsUnit (n : K)) :
    (kummerMapAdd K n hn).ker = (powerSubgroup Kˣ n).toAddSubgroup := by
  have hker : ∀ c : Additive Kˣ, kummerMapAdd K n hn c = 0 ↔
      baseUnitsEquivInvariants K c ∈ (explicitCoeff0 (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (kummerShortExact K n hn).projDistribMulActionHom).range := fun c => by
    rw [(kummerShortExact K n hn).explicitLongExact_H0C]
    exact (AddMonoidHom.mem_ker (f := (kummerShortExact K n hn).explicitDelta0)).symm
  ext c
  rw [AddMonoidHom.mem_ker, hker, Additive.mem_toAddSubgroup, mem_powerSubgroup_iff]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨v, hv⟩ => ⟨baseUnitsEquivInvariants K (Additive.ofMul v), ?_⟩⟩
  · obtain ⟨d, rfl⟩ := (baseUnitsEquivInvariants K).surjective u
    rw [explicitCoeff0_baseUnitsEquivInvariants] at hu
    exact ⟨d.toMul, congrArg Additive.toMul ((baseUnitsEquivInvariants K).injective hu)⟩
  · rw [explicitCoeff0_baseUnitsEquivInvariants, toMul_ofMul, hv]
    exact congrArg (baseUnitsEquivInvariants K) (Additive.ofMul.apply_symm_apply c)

/-- **The kernel of the multiplicative Kummer map is `(Kˣ)ⁿ`.** -/
theorem ker_kummerMap (hn : IsUnit (n : K)) :
    (kummerMap K n hn).ker = powerSubgroup Kˣ n := by
  ext a
  rw [MonoidHom.mem_ker, kummerMap_apply, ofAdd_eq_one, ← kummerMapAdd_apply,
    ← AddMonoidHom.mem_ker, ker_kummerMapAdd, Additive.mem_toAddSubgroup]
  simp only [toMul_ofMul]

/-- **A unit has trivial Kummer class exactly when it is an `n`th power in `K`.** -/
theorem kummerMap_eq_one_iff (hn : IsUnit (n : K)) (a : Kˣ) :
    kummerMap K n hn a = 1 ↔ ∃ b : Kˣ, b ^ n = a := by
  rw [← MonoidHom.mem_ker, ker_kummerMap, mem_powerSubgroup_iff]

/-! ### The Kummer map on power classes -/

variable (K n)

/-- **The Kummer map on power classes**, `Kˣ ⧸ (Kˣ)ⁿ → H¹(G_K, μₙ)`. It is injective
(`TauCeti.kummerClassMap_injective`) and surjective, and `TauCeti.kummerIso` is the resulting
isomorphism. -/
def kummerClassMap (hn : IsUnit (n : K)) :
    powerClassQuotient Kˣ n →*
      Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :=
  QuotientGroup.lift (powerSubgroup Kˣ n) (kummerMap K n hn) <| by
    rw [ker_kummerMap hn]

/-- The quotient Kummer map agrees with `kummerMap` on representatives. -/
@[simp]
theorem kummerClassMap_mk (hn : IsUnit (n : K)) (a : Kˣ) :
    kummerClassMap K n hn (QuotientGroup.mk a) = kummerMap K n hn a :=
  QuotientGroup.lift_mk' (powerSubgroup Kˣ n) (by rw [ker_kummerMap hn]) a

/-- The quotient Kummer map sends the named power class of `a` to its Kummer class. -/
theorem kummerClassMap_powerClassHom (hn : IsUnit (n : K)) (a : Kˣ) :
    kummerClassMap K n hn (powerClassHom Kˣ n a) = kummerMap K n hn a := by
  rw [powerClassHom_apply, kummerClassMap_mk]

/-- **`Kˣ ⧸ (Kˣ)ⁿ` injects into `H¹(G_K, μₙ)`**, the kernel of the Kummer map being exactly the
`n`th powers. -/
theorem kummerClassMap_injective (hn : IsUnit (n : K)) :
    Function.Injective (kummerClassMap K n hn) :=
  (QuotientGroup.injective_lift_iff _ _ _).2 (ker_kummerMap hn).symm

/-! ### Surjectivity and the Kummer isomorphism -/

variable {K n}

/-- **Hilbert 90 for cocycles with values in the roots of unity**: a continuous cocycle `ψ` on a
closed subgroup `I` of `G_K` with values in `μₙ` is `σ ↦ σ γ / γ` for some unit `γ` of `Kˢ`. -/
theorem exists_smul_sub_eq_kummerCoeffIncl_of_isClosed {I : Subgroup (AbsoluteGaloisGroup K)}
    (hI : IsClosed (I : Set (AbsoluteGaloisGroup K))) (ψ : Z1 I (KummerCoeff K n)) :
    ∃ γ : UnitsCoeff K, ∀ σ : I, (σ : AbsoluteGaloisGroup K) • γ - γ =
      kummerCoeffIncl K n ((ψ : I → KummerCoeff K n) σ) := by
  have := subsingleton_H1_unitsCoeff_of_isClosed K I hI
  let c := cocyclesMap1 I (KummerCoeff K n) I (UnitsCoeff K) (ContinuousMonoidHom.id I)
    (kummerCoeffIncl K n) continuous_of_discreteTopology
    (fun σ ↦ kummerCoeffIncl_equivariant K n σ) ψ
  obtain ⟨γ, hγ⟩ := mem_B1_iff.1
    (H1pi_eq_zero_iff.1 (Subsingleton.elim (c : H1 I (UnitsCoeff K)) 0))
  exact ⟨γ, fun σ ↦ (hγ σ).trans (cocyclesMap1_apply ..)⟩

/-- **Every class of `H¹(G_K, μₙ)` is a Kummer class**, by Hilbert 90: the class dies in
`H¹(G_K, (Kˢ)ˣ) = 0`, so it is the image of the connecting map of the Kummer sequence. -/
theorem kummerMap_surjective (hn : IsUnit (n : K)) : Function.Surjective (kummerMap K n hn) := by
  intro y
  have hy : Multiplicative.toAdd y ∈ (kummerShortExact K n hn).explicitDelta0.range := by
    rw [(kummerShortExact K n hn).explicitLongExact_H1A, AddMonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := hy
  obtain ⟨c, rfl⟩ := (baseUnitsEquivInvariants K).surjective u
  exact ⟨c.toMul, by rw [kummerMap_apply, ofMul_toMul, hu, ofAdd_toAdd]⟩

variable (K n)

/-- **The Kummer isomorphism** `Kˣ ⧸ (Kˣ)ⁿ ≃* H¹(G_K, μₙ)` (NSW (6.2.1) and the display following
it), for `n` invertible in `K`. It is `TauCeti.kummerClassMap`, which is injective since the
kernel of the Kummer map is `(Kˣ)ⁿ` and surjective by Hilbert 90. -/
def kummerIso (hn : IsUnit (n : K)) :
    powerClassQuotient Kˣ n ≃* Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :=
  MulEquiv.ofBijective (kummerClassMap K n hn)
    ⟨kummerClassMap_injective K n hn, fun y => by
      obtain ⟨a, rfl⟩ := kummerMap_surjective hn y
      exact ⟨QuotientGroup.mk a, kummerClassMap_mk K n hn a⟩⟩

/-- The Kummer isomorphism is the Kummer map on power classes. -/
@[simp]
theorem kummerIso_apply (hn : IsUnit (n : K)) (x : powerClassQuotient Kˣ n) :
    kummerIso K n hn x = kummerClassMap K n hn x :=
  (rfl)

/-- The Kummer isomorphism sends the power class of `a` to the Kummer class of `a`. -/
theorem kummerIso_mk (hn : IsUnit (n : K)) (a : Kˣ) :
    kummerIso K n hn (QuotientGroup.mk a) = kummerMap K n hn a := by
  rw [kummerIso_apply, kummerClassMap_mk]

/-- **`H¹(G_K, μₙ)` is finite as soon as `Kˣ ⧸ (Kˣ)ⁿ` is**, for `n` invertible in `K`: the two
groups are identified by the Kummer isomorphism. -/
theorem finite_H1_kummerCoeff (hn : IsUnit (n : K)) [Finite (powerClassQuotient Kˣ n)] :
    Finite (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :=
  Finite.of_equiv _ ((kummerIso K n hn).toEquiv.trans Multiplicative.toAdd)

variable {K n} in
/-- **`n` kills `H¹(G_K, μₙ)`**, as it kills the coefficients `μₙ`. -/
theorem nsmul_H1_kummerCoeff_eq_zero (x : H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :
    n • x = 0 :=
  nsmul_H1_eq_zero (nsmul_additive_rootsOfUnity_eq_zero n) x

variable {K n} in
/-- `n` kills the discrete first cohomology group with coefficients in `μₙ`. -/
theorem nsmul_discreteH1_kummerCoeff_eq_zero
    (x : DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) : n • x = 0 := by
  apply (discreteH1Equiv _ _).injective
  simp only [map_nsmul, map_zero]
  exact nsmul_H1_kummerCoeff_eq_zero _

variable {K n} in
/-- **`H¹` of a cyclic trivial module over a field containing the roots of unity.** Let `K` be a
field containing a primitive `n`th root of unity and with `Kˣ ⧸ (Kˣ)ⁿ` finite, and `H` a
topological group isomorphic to `G_K`. Then `H¹(H, M)` is finite for every cyclic discrete
`H`-module `M` of order `n` with trivial action: such a module is `μₙ(Kˢ)`
(`TauCeti.finite_H1_kummerCoeff`). Continuity of the action, needed to state `H¹(H, M)`, holds
automatically because the action is trivial; the final argument defaults to that proof, so callers
never need to supply it. -/
theorem finite_H1_of_isPrimitiveRoot_of_natCard_eq [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) [Finite (powerClassQuotient Kˣ n)] {H : Type*} [Group H]
    [TopologicalSpace H] (φ : AbsoluteGaloisGroup K ≃ₜ* H) (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction H M] [IsAddCyclic M]
    (hM : Nat.card M = n) (htriv : ∀ (h : H) (m : M), h • m = m)
    (_ : ContinuousSMul H M := continuousSMul_of_forall_smul_eq_self htriv) :
    Finite (H1 H M) := by
  have := hζ.neZero'
  have := finite_H1_kummerCoeff K n (NeZero.ne (n : K)).isUnit
  have hcard : Nat.card (KummerCoeff K n) = Nat.card M :=
    (natCard_kummerCoeff (NeZero.ne (n : K)).isUnit).trans hM.symm
  exact Finite.of_equiv _ (explicitMap1Equiv H M (AbsoluteGaloisGroup K) (KummerCoeff K n) φ
    (addEquivOfAddCyclicCardEq hcard.symm) continuous_of_discreteTopology
    continuous_of_discreteTopology fun g m ↦ by
      rw [htriv, smul_kummerCoeff_eq_self hζ]).symm.toEquiv

/-! ### Changing the level of the roots of unity

For `m ∣ n` with `n ≠ 0`, raising to the power `n / m` maps `μₙ` onto `μₘ` (at `n = 0` it is the
zero map, since `0 / m = 0`). On Kummer classes it is the change of level: an `n`th root `α` of
`a` gives the `m`th root `α ^ (n / m)` of the same `a`, and
`(g α / α) ^ (n / m) = g α ^ (n / m) / α ^ (n / m)`. When `n` is invertible in `K`, every class
at level `m` is a Kummer class, so the induced map on `H¹` is surjective
(`TauCeti.explicitCoeff1_kummerCoeffPow_surjective`). -/

variable {K n}

variable (K) in
/-- **The power map `μₙ → μₘ`**, `ζ ↦ ζ ^ (n / m)` for `m ∣ n`, as an equivariant homomorphism
of Kummer coefficients. It carries the Kummer class of `a` at level `n` to the Kummer class of
`a` at level `m` (`TauCeti.explicitCoeff1_kummerCoeffPow_kummerMap`). -/
def kummerCoeffPow {m : ℕ} (h : m ∣ n) :
    KummerCoeff K n →+[AbsoluteGaloisGroup K] KummerCoeff K m where
  toAddMonoidHom := (rootsOfUnityPowOfDvd h).toAdditive
  map_smul' g x := Additive.toMul.injective (Subtype.ext (by simp [smul_pow']))

/-- The power map `μₙ → μₘ` raises a root of unity to the power `n / m`. -/
@[simp]
theorem coe_toMul_kummerCoeffPow {m : ℕ} (h : m ∣ n) (x : KummerCoeff K n) :
    ((kummerCoeffPow K h x).toMul : (SeparableClosure K)ˣ) =
      (x.toMul : (SeparableClosure K)ˣ) ^ (n / m) :=
  coe_rootsOfUnityPowOfDvd_apply h x.toMul

/-- Two roots of unity have the same image under the power map `μₙ → μₘ` exactly when their
`n / m`-th powers agree in `μₙ`. -/
theorem kummerCoeffPow_eq_kummerCoeffPow_iff {m : ℕ} (h : m ∣ n) {x y : KummerCoeff K n} :
    kummerCoeffPow K h x = kummerCoeffPow K h y ↔ (n / m) • x = (n / m) • y := by
  rw [← Additive.toMul.injective.eq_iff, ← Additive.toMul.injective.eq_iff, toMul_nsmul,
    toMul_nsmul]
  -- `kummerCoeffPow` is by definition `rootsOfUnityPowOfDvd`, written additively
  exact rootsOfUnityPowOfDvd_eq_iff h

/-- The power map `μₙ → μₙ` is the identity, when `n ≠ 0`. -/
@[simp]
theorem kummerCoeffPow_self [NeZero n] (x : KummerCoeff K n) :
    kummerCoeffPow K dvd_rfl x = x :=
  congrArg Additive.ofMul (DFunLike.congr_fun rootsOfUnityPowOfDvd_refl x.toMul)

/-- The power maps compose: `μₙ → μₘ → μₗ` is the power map `μₙ → μₗ`. -/
@[simp]
theorem kummerCoeffPow_kummerCoeffPow {l m : ℕ} (hlm : l ∣ m) (hmn : m ∣ n)
    (x : KummerCoeff K n) :
    kummerCoeffPow K hlm (kummerCoeffPow K hmn x) = kummerCoeffPow K (hlm.trans hmn) x :=
  congrArg Additive.ofMul (DFunLike.congr_fun (rootsOfUnityPowOfDvd_comp hlm hmn) x.toMul)

/-- **The power map `μₙ → μₘ` is surjective** for `m ∣ n` and `n ≠ 0`; it is not necessary that `n`
is invertible in `K`. -/
theorem kummerCoeffPow_surjective [NeZero n] {m : ℕ} (h : m ∣ n) :
    Function.Surjective (kummerCoeffPow K h) := fun x => by
  obtain ⟨y, hy⟩ := rootsOfUnityPowOfDvd_surjective (SeparableClosure K) h x.toMul
  exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩

/-- The power map `μₙ → μₘ` and the identity of `G_K` form a compatible pair. -/
theorem kummerCoeffPow_id_smul {m : ℕ} (h : m ∣ n) (g : AbsoluteGaloisGroup K)
    (x : KummerCoeff K n) :
    (kummerCoeffPow K h : KummerCoeff K n →+ KummerCoeff K m)
        (ContinuousMonoidHom.id (AbsoluteGaloisGroup K) g • x) =
      g • (kummerCoeffPow K h : KummerCoeff K n →+ KummerCoeff K m) x := by
  simp

/-- **The power map `μₙ → μₘ` changes the level of Kummer classes**: for `m ∣ n`, it sends the
Kummer class of `a` in `H¹(G_K, μₙ)` to the Kummer class of `a` in `H¹(G_K, μₘ)`. -/
theorem explicitCoeff1_kummerCoeffPow_kummerMap (hn : IsUnit (n : K)) {m : ℕ} (h : m ∣ n)
    (a : Kˣ) :
    explicitCoeff1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (kummerCoeffPow K h)
        continuous_of_discreteTopology (Multiplicative.toAdd (kummerMap K n hn a)) =
      Multiplicative.toAdd
        (kummerMap K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn) a) := by
  rw [kummerMap_apply, kummerMap_apply, toAdd_ofAdd, toAdd_ofAdd, explicitCoeff1_eq_explicitMap1]
  exact (kummerShortExact K n hn).explicitDelta0_naturality (kummerShortExact K m _)
    (ContinuousMonoidHom.id _) (kummerCoeffPow K h) (unitsCoeffPow K (n / m)) (AddMonoidHom.id _)
    _ (fun _ _ => unitsCoeffPow_equivariant K (n / m) _ _)
    (fun _ => Additive.toMul.injective (by simp))
    (fun _ => Additive.toMul.injective (by simp [← pow_mul, Nat.div_mul_cancel h]))
    _ _ rfl

/-- **The power map `μₙ → μₘ` is surjective on `H¹`** for `m ∣ n` and `n` invertible in `K`:
every class of `H¹(G_K, μₘ)` is the Kummer class of some `a ∈ Kˣ`, which is the image of the
Kummer class of `a` at level `n`. -/
theorem explicitCoeff1_kummerCoeffPow_surjective (hn : IsUnit (n : K)) {m : ℕ} (h : m ∣ n) :
    Function.Surjective (explicitCoeff1 (AbsoluteGaloisGroup K) (KummerCoeff K n)
      (kummerCoeffPow K h) continuous_of_discreteTopology) := by
  have hm : IsUnit (m : K) := isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn
  intro y
  obtain ⟨a, ha⟩ := kummerMap_surjective hm (Multiplicative.ofAdd y)
  exact ⟨Multiplicative.toAdd (kummerMap K n hn a), by
    rw [explicitCoeff1_kummerCoeffPow_kummerMap hn h, ha, toAdd_ofAdd]⟩

/-- In the units of the separable closure, the power map `μₙ → μₘ` is multiplication by `n / m`
on second cohomology classes, for `m ∣ n`. -/
theorem explicitCoeff2_kummerCoeffInclHom_kummerCoeffPow {m : ℕ} (h : m ∣ n)
    (x : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :
    explicitCoeff2 _ _ (kummerCoeffInclHom K m) continuous_of_discreteTopology
        (explicitCoeff2 _ _ (kummerCoeffPow K h) continuous_of_discreteTopology x) =
      (n / m) • explicitCoeff2 _ _ (kummerCoeffInclHom K n) continuous_of_discreteTopology x := by
  let q : UnitsCoeff K →+[AbsoluteGaloisGroup K] UnitsCoeff K :=
    SMulCommClass.toDistribMulActionHom _ _ (n / m)
  -- `q` is by definition the multiplication by `n / m`
  have hq_apply (y : UnitsCoeff K) : q y = (n / m) • y := rfl
  have hq : (kummerCoeffInclHom K m).comp (kummerCoeffPow K h) =
      q.comp (kummerCoeffInclHom K n) := by
    refine DistribMulActionHom.ext fun y ↦ Additive.toMul.injective ?_
    simp only [DistribMulActionHom.comp_apply, hq_apply, toMul_nsmul,
      kummerCoeffInclHom_apply, toMul_kummerCoeffIncl, coe_toMul_kummerCoeffPow]
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
  simp only [hq]
  rw [explicitCoeff2_comp _ _ _ q continuous_of_discreteTopology continuous_of_discreteTopology,
    AddMonoidHom.comp_apply, explicitCoeff2_eq_nsmul _ _ q _ hq_apply]

variable (K n)

/-! ### The Kummer map against canonical continuous cohomology -/

/-- **The canonical Kummer map** from units of `K` to Mathlib's continuous cohomology of the
Kummer coefficient module. It is the explicit Kummer map transported through the degree-one
comparison isomorphism. -/
def kummerMapCanonical (hn : IsUnit (n : K)) :
    Kˣ →* Multiplicative
      (continuousCohomology 1
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n))) :=
  AddMonoidHom.toMultiplicativeRight <|
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
      (KummerCoeff K n)).toAddMonoidHom.comp
        (AddMonoidHom.toMultiplicativeRight.symm (kummerMap K n hn))

/-- **The explicit and canonical Kummer maps agree.** The degree-one comparison sends the
explicit Kummer class of a unit to its canonical continuous-cohomology class. -/
@[simp]
theorem explicitIso_kummerMap (hn : IsUnit (n : K)) (a : Kˣ) :
    Multiplicative.toAdd (kummerMapCanonical K n hn a) =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
        (KummerCoeff K n) (Multiplicative.toAdd (kummerMap K n hn a)) :=
  -- The defining equation of `kummerMapCanonical`, which is `kummerMap` followed by the
  -- comparison isomorphism. Not a `rw` chain: each `rw` step re-checks a large motive.
  (rfl)

/-- **The canonical Kummer map is the connecting map of the Kummer sequence.** The class of a unit
`a` is the image under the degree-zero connecting map `δ⁰` of `kummerShortExact` of `a`, read in
`H⁰(G_K, (Kˢ)ˣ)` through `baseUnitsEquivInvariants` and `explicitH0IsoContinuousCohomology`. -/
theorem toAdd_kummerMapCanonical (hn : IsUnit (n : K)) (a : Kˣ) :
    Multiplicative.toAdd (kummerMapCanonical K n hn a) =
      (dsimp% only ((kummerShortExact K n hn).delta 0).hom
        ((explicitH0IsoContinuousCohomology (AbsoluteGaloisGroup K) (UnitsCoeff K)).hom
          (baseUnitsEquivInvariants K (Additive.ofMul a)))) := by
  rw [ContCohomology.DiscreteShortExact.explicitIso_delta0, explicitIso_kummerMap, kummerMap_apply,
    toAdd_ofAdd, explicitH1IsoContinuousCohomology_hom_apply, AddEquiv.apply_symm_apply]

/-- **Canonical Kummer classes in compatible pairs**: the map on continuous cohomology induced by a
compatible pair `φ : G_L → G_K`, `f : μₙ(Kˢ) → μₘ(Lˢ)` carries the canonical Kummer class of `a` to
that of `b` exactly when the explicit pullback along the pair carries the explicit Kummer class of
`a` to that of `b`. -/
theorem resMap_kummerMapCanonical_eq_iff {K L : Type u} [Field K] [Field L] {n m : ℕ}
    (hn : IsUnit (n : K)) (hm : IsUnit (m : L))
    (φ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K) (f : KummerCoeff K n →+ KummerCoeff L m)
    (hf : ∀ g x, f (φ g • x) = g • f x) (a : Kˣ) (b : Lˣ) :
    _root_.ContinuousCohomology.resMap φ
        (ofDiscreteModulePair (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K)
          f.toIntLinearMap hf) 1 (kummerMapCanonical K n hn a).toAdd =
        (kummerMapCanonical L m hm b).toAdd ↔
      explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
        (KummerCoeff L m) φ f continuous_of_discreteTopology hf (kummerMap K n hn a).toAdd =
        (kummerMap L m hm b).toAdd :=
  -- a chain of equalities rather than `rw`, whose motives are expensive to check here
  (Eq.congr ((congrArg _ (explicitIso_kummerMap K n hn a)).trans
    (explicitH1AddEquivContinuousCohomology_map (AbsoluteGaloisGroup K) (KummerCoeff K n)
      (AbsoluteGaloisGroup L) (KummerCoeff L m) φ f hf _)) (explicitIso_kummerMap L m hm b)).trans
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (KummerCoeff L m)).injective.eq_iff

variable {K n} in
/-- **The power map `μₙ → μₘ` changes the level of canonical Kummer classes**: for `m ∣ n`, the map
it induces on continuous cohomology sends the Kummer class of `a` in `H¹(G_K, μₙ)` to the Kummer
class of `a` in `H¹(G_K, μₘ)`. -/
theorem resMap_kummerCoeffPow_kummerMapCanonical (hn : IsUnit (n : K)) {m : ℕ} (h : m ∣ n)
    (a : Kˣ) :
    _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.id (AbsoluteGaloisGroup K))
        (ofDiscreteModulePair (ContinuousMonoidHom.id (AbsoluteGaloisGroup K) :
            AbsoluteGaloisGroup K →* AbsoluteGaloisGroup K)
          (kummerCoeffPow K h : KummerCoeff K n →+ KummerCoeff K m).toIntLinearMap
          (kummerCoeffPow_id_smul h)) 1 (kummerMapCanonical K n hn a).toAdd =
      (kummerMapCanonical K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn) a).toAdd := by
  refine (resMap_kummerMapCanonical_eq_iff hn _ _ _ (kummerCoeffPow_id_smul h) a a).2 ?_
  rw [← explicitCoeff1_kummerCoeffPow_kummerMap hn h, explicitCoeff1_eq_explicitMap1]

/-! ### Transport to another coefficient model -/

/-- An equivariant equivalence from the Kummer coefficients to a discrete additive module
transports continuity of the Galois action to that module. -/
theorem continuousSMul_of_kummerCoeff_equiv
    (μ : Type*) [AddCommGroup μ] [TopologicalSpace μ]
    [DiscreteTopology μ] [DistribMulAction (AbsoluteGaloisGroup K) μ]
    (e : KummerCoeff K n ≃+ μ)
    (hequiv : ∀ (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n), e (g • x) = g • e x) :
    ContinuousSMul (AbsoluteGaloisGroup K) μ := by
  have hinv (g : AbsoluteGaloisGroup K) (x : μ) : e.symm (g • x) = g • e.symm x :=
    AddEquiv.symm_map_smul_of_map_smul e hequiv g x
  let h : μ ≃ₜ KummerCoeff K n := Homeomorph.ofDiscrete e.symm.toEquiv
  exact h.isInducing.continuousSMul continuous_id fun {g x} => hinv g x

/-- **The Kummer isomorphism transported to another discrete model of `μₙ`.** The identification
of coefficients must be `G_K`-equivariant; a bare additive equivalence would not determine the
same Galois module and hence would not induce an equivalence on cohomology. -/
def kummerIsoTransport (hn : IsUnit (n : K))
    (μ : Type*) [AddCommGroup μ] [TopologicalSpace μ]
    [DiscreteTopology μ] [DistribMulAction (AbsoluteGaloisGroup K) μ]
    (e : KummerCoeff K n ≃+ μ)
    (hequiv : ∀ (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n), e (g • x) = g • e x) :
    by
      letI := continuousSMul_of_kummerCoeff_equiv K n μ e hequiv
      exact powerClassQuotient Kˣ n ≃* Multiplicative (H1 (AbsoluteGaloisGroup K) μ) := by
  letI := continuousSMul_of_kummerCoeff_equiv K n μ e hequiv
  exact (kummerIso K n hn).trans <| AddEquiv.toMultiplicative <|
    explicitCoeff1Equiv (AbsoluteGaloisGroup K) (KummerCoeff K n) e
      continuous_of_discreteTopology continuous_of_discreteTopology hequiv

/-- Transporting the Kummer isomorphism applies the original Kummer isomorphism and then the
coefficient equivalence on `H¹`. -/
@[simp]
theorem kummerIsoTransport_apply (hn : IsUnit (n : K))
    (μ : Type*) [AddCommGroup μ] [TopologicalSpace μ]
    [DiscreteTopology μ] [DistribMulAction (AbsoluteGaloisGroup K) μ]
    (e : KummerCoeff K n ≃+ μ)
    (hequiv : ∀ (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n), e (g • x) = g • e x)
    (x : powerClassQuotient Kˣ n) :
    by
      letI := continuousSMul_of_kummerCoeff_equiv K n μ e hequiv
      exact kummerIsoTransport K n hn μ e hequiv x =
        Multiplicative.ofAdd
          (explicitCoeff1Equiv (AbsoluteGaloisGroup K) (KummerCoeff K n) e
            continuous_of_discreteTopology continuous_of_discreteTopology hequiv
            (Multiplicative.toAdd (kummerIso K n hn x))) := by
  let _ := continuousSMul_of_kummerCoeff_equiv K n μ e hequiv
  rw [kummerIsoTransport, MulEquiv.trans_apply, AddEquiv.toMultiplicative_apply_apply]

/-! ### Restriction along a field extension -/

section Restriction

variable (L : Type*) [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)

/-- **The Kummer coefficients of `K` as Kummer coefficients of `L`**, along a `K`-embedding
`σ : L →ₐ[K] Kˢ`: the chosen identification `separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ`
extending `σ`, read backwards on the `n`th roots of unity. It is equivariant for the action of
`G_L` on `μₙ(Lˢ)` and its action on `μₙ(Kˢ)` through `G_L ≃ₜ* Gal(Kˢ/σ(L)) ≤ G_K`
(`TauCeti.kummerCoeffMap_smul`). -/
def kummerCoeffMap : KummerCoeff K n →+ KummerCoeff L n :=
  (restrictRootsOfUnity (separableClosureRingEquiv K L σ).symm n).toAdditive

/-- `kummerCoeffMap` applies the inverse identification of separable closures to a root of
unity. -/
@[simp]
theorem toMul_kummerCoeffMap (x : KummerCoeff K n) :
    ((kummerCoeffMap K n L σ x).toMul : (SeparableClosure L)ˣ) =
      Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom x.toMul :=
  (rfl)

/-- **`kummerCoeffMap` is equivariant** along `G_L ≃ₜ* Gal(Kˢ/σ(L))`: an automorphism `g` of
`Lˢ` over `L` acts on `μₙ(Kˢ)` through its image in the subgroup of `G_K` fixing `σ(L)`, which is
`g` conjugated by the identification of separable closures. This is the compatibility making
`(absoluteGaloisGroupEquivFixingSubgroup K L σ, kummerCoeffMap K n L σ)` a compatible pair. -/
@[simp↓]
theorem kummerCoeffMap_smul (g : AbsoluteGaloisGroup L) (x : KummerCoeff K n) :
    kummerCoeffMap K n L σ
        ((absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom g • x) =
      g • kummerCoeffMap K n L σ x :=
  Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
    simp [Subgroup.smul_def, -map_smul]

/-- The coefficient maps of restriction commute with the inclusion `μₙ ↪ (Kˢ)ˣ` of the Kummer
sequence. -/
@[simp]
theorem unitsCoeffMap_kummerCoeffIncl (x : KummerCoeff K n) :
    unitsCoeffMap K L σ (kummerCoeffIncl K n x) =
      kummerCoeffIncl L n (kummerCoeffMap K n L σ x) :=
  Additive.toMul.injective <| Units.ext <| by simp

/-- **Restriction on the Kummer `H¹` along a `K`-embedding `σ : L →ₐ[K] Kˢ`**,
`H¹(G_K, μₙ) → H¹(G_L, μₙ)`: restriction to the subgroup `Gal(Kˢ/σ(L)) ≤ G_K` fixing `σ(L)`,
followed by the pullback along `absoluteGaloisGroupEquivFixingSubgroup K L σ : G_L ≃ₜ* Gal(Kˢ/σ(L))`
with the coefficient identification `kummerCoeffMap`. The embedding realises `G_L` as the subgroup
of `G_K` fixing `σ(L)`, so `L` is algebraic and separable over `K`; pullback along an arbitrary
extension is `TauCeti.explicitMap1_kummerMap`. Written multiplicatively, like `TauCeti.kummerIso`.
-/
def kummerRes :
    Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) →*
      Multiplicative (H1 (AbsoluteGaloisGroup L) (KummerCoeff L n)) :=
  AddMonoidHom.toMultiplicative <|
    (explicitMap1 (↥σ.fieldRange.fixingSubgroup) (KummerCoeff K n) (AbsoluteGaloisGroup L)
      (KummerCoeff L n)
      (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
      (kummerCoeffMap K n L σ) continuous_of_discreteTopology (kummerCoeffMap_smul K n L σ)).comp
      (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) σ.fieldRange.fixingSubgroup)

/-- `kummerRes` is restriction to the subgroup fixing `σ(L)` followed by the transport to `G_L`
along `absoluteGaloisGroupEquivFixingSubgroup K L σ` and `kummerCoeffMap`. -/
theorem toAdd_kummerRes (x : Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n))) :
    (kummerRes K n L σ x).toAdd =
      explicitMap1 (↥σ.fieldRange.fixingSubgroup) (KummerCoeff K n) (AbsoluteGaloisGroup L)
        (KummerCoeff L n)
        (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
        (kummerCoeffMap K n L σ) continuous_of_discreteTopology (kummerCoeffMap_smul K n L σ)
        (explicitRes1 (AbsoluteGaloisGroup K) (KummerCoeff K n) σ.fieldRange.fixingSubgroup
          x.toAdd) :=
  (rfl)

variable {K n L} in
/-- **Transporting an `n`th root to `Lˢ`**: if `α ∈ Kˢ` is an `n`th root of `a ∈ Kˣ`, its image
under the inverse of the identification `separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ` is an `n`th
root of the image of `a` in `Lˣ`. -/
theorem units_map_separableClosureRingEquiv_symm_pow
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom α ^ n =
      Units.map (algebraMap L (SeparableClosure L)).toMonoidHom
        (Units.map (algebraMap K L).toMonoidHom a) := by
  rw [← map_pow, hα]
  ext
  simp [← IsScalarTower.algebraMap_apply]

variable {K n L} in
/-- **Transporting an `n`th root of a conjugate to `Lˢ`**: if `α ∈ Kˢ` is an `n`th root of `σ b`
for `b ∈ Lˣ`, its image under the inverse of the identification
`separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ` is an `n`th root of `b`. -/
theorem units_map_separableClosureRingEquiv_symm_pow_eq {b : Lˣ}
    (hα : (α : SeparableClosure K) ^ n = σ b) :
    Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom α ^ n =
      Units.map (algebraMap L (SeparableClosure L)).toMonoidHom b := by
  ext
  simp [← map_pow, hα]

/-- **Restriction of a Kummer cocycle class**: restricting the class of `g ↦ g α / α` to `G_L`
gives the class of `h ↦ h β / β`, where `β ∈ Lˢ`, the image of the root `α` under the
identification of separable closures, is an `n`th root of the image of `a` in `Lˣ`. The form for
Kummer classes of units, with `n` invertible in `K`, is `TauCeti.kummerRes_kummerMap`. -/
@[simp]
theorem kummerRes_kummerCocycleClass
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    kummerRes K n L σ (Multiplicative.ofAdd (kummerCocycleClass hα)) =
      Multiplicative.ofAdd
        (kummerCocycleClass (units_map_separableClosureRingEquiv_symm_pow σ hα)) := by
  refine Multiplicative.toAdd.injective ?_
  -- `simp only` rather than `rw`: each `rw` step re-type-checks its motive over this large goal.
  simp only [toAdd_kummerRes, toAdd_ofAdd, kummerCocycleClass_def, H1pi, QuotientAddGroup.mk'_apply,
    explicitRes1_mk, explicitMap1_mk]
  congr 1
  refine Subtype.ext <| funext fun g => Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
  simp [cocyclesMap1_apply]

/-- **Restriction of Kummer classes along a field extension**: for a `K`-embedding
`σ : L →ₐ[K] Kˢ`, restriction `H¹(G_K, μₙ) → H¹(G_L, μₙ)` sends the Kummer class of `a ∈ Kˣ` to the
Kummer class of its image in `Lˣ`. -/
@[simp↓]
theorem kummerRes_kummerMap (hn : IsUnit (n : K)) (a : Kˣ) :
    kummerRes K n L σ (kummerMap K n hn a) =
      kummerMap L n (by simpa using hn.map (algebraMap K L))
        (Units.map (algebraMap K L).toMonoidHom a) := by
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap K L)
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hn a
  rw [← ofAdd_toAdd (kummerMap K n hn a), kummerMap_eq_kummerCocycleClass hn hα,
    kummerRes_kummerCocycleClass K n L σ hα,
    ← kummerMap_eq_kummerCocycleClass hnL, ofAdd_toAdd]

/-- **The restriction square of the Kummer isomorphism** (NSW, the display after (6.2.1)): for a
`K`-embedding `σ : L →ₐ[K] Kˢ`, restriction `H¹(G_K, μₙ) → H¹(G_L, μₙ)` corresponds under the
Kummer isomorphisms to the map of power classes `Kˣ ⧸ (Kˣ)ⁿ → Lˣ ⧸ (Lˣ)ⁿ` induced by `K → L`. No
finiteness of `L/K` is needed. -/
@[simp↓]
theorem kummerIso_res (hn : IsUnit (n : K))
    (x : powerClassQuotient Kˣ n) :
    kummerRes K n L σ (kummerIso K n hn x) =
      kummerIso L n (by simpa using hn.map (algebraMap K L))
        (powerClassMap n (Units.map (algebraMap K L).toMonoidHom) x) := by
  induction x using QuotientGroup.induction_on with
  | H a => rw [kummerIso_mk, powerClassMap_mk, kummerIso_mk, kummerRes_kummerMap]

end Restriction

/-! ### Pullback along an arbitrary field extension -/

section BaseChange

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
variable (n : ℕ) (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- The coefficient map on roots of unity induced by an embedding of separable closures. -/
def kummerCoeffBaseChange : KummerCoeff K n →+ KummerCoeff L n :=
  (restrictRootsOfUnity τ n).toAdditive

/-- The coefficient map applies the embedding to the underlying root of unity. -/
@[simp]
theorem toMul_kummerCoeffBaseChange (x : KummerCoeff K n) :
    ((kummerCoeffBaseChange n τ x).toMul : (SeparableClosure L)ˣ) =
      Units.map (τ : SeparableClosure K →* SeparableClosure L) x.toMul :=
  (rfl)

/-- The roots-of-unity coefficient map is equivariant along the induced Galois map. -/
theorem kummerCoeffBaseChange_smul (g : AbsoluteGaloisGroup L) (x : KummerCoeff K n) :
    kummerCoeffBaseChange n τ (absoluteGaloisGroupMap τ g • x) =
      g • kummerCoeffBaseChange n τ x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  simp [kummerCoeffBaseChange, absoluteGaloisGroupMap_commutes]

/-- Base change of Kummer coefficients along the identity of `Kˢ` is the identity. -/
@[simp]
theorem kummerCoeffBaseChange_id :
    kummerCoeffBaseChange n (AlgHom.id K (SeparableClosure K)) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x ↦ Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp

/-- Precomposing the embedding `τ` with an automorphism `g` of `Kˢ` over `K` precomposes base change
of Kummer coefficients with the action of `g`. -/
theorem kummerCoeffBaseChange_comp (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n) :
    kummerCoeffBaseChange n (τ.comp (g : SeparableClosure K →ₐ[K] SeparableClosure K)) x =
      kummerCoeffBaseChange n τ (g • x) := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp

/-- In a tower `K → L → M`, base change of Kummer coefficients along the composite embedding
`Kˢ → Lˢ → Mˢ` is the composite of the two base changes. -/
theorem kummerCoeffBaseChange_compSeparableClosure {M : Type*} [Field M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] (τ' : SeparableClosure L →ₐ[L] SeparableClosure M) :
    kummerCoeffBaseChange n (compSeparableClosure τ τ') =
      (kummerCoeffBaseChange n τ').comp (kummerCoeffBaseChange n τ) := by
  refine AddMonoidHom.ext fun x ↦ Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp

variable {n} in
/-- **An extension of fields does not change the roots of unity of a separable closure**: for
`n ≠ 0`, every `K`-embedding `Kˢ → Lˢ` restricts to an isomorphism `μₙ(Kˢ) → μₙ(Lˢ)`. The extension
`L/K` is arbitrary, and `n` may be divisible by the characteristic. -/
theorem _root_.AlgHom.kummerCoeffBaseChange_bijective [NeZero n]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Bijective (kummerCoeffBaseChange n τ) := by
  refine ⟨restrictRootsOfUnity_injective τ n τ.injective, fun y ↦ ?_⟩
  -- a root of unity of `Lˢ` lies in the separably closed subfield `Kˢ`
  let := (τ : SeparableClosure K →+* SeparableClosure L).toAlgebra
  have hy := (mem_rootsOfUnity' n _).1 y.toMul.property
  have hfin := isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, hy⟩
  obtain ⟨z, hz⟩ := hfin.mem_range_algebraMap_of_isSepClosed (SeparableClosure K)
  have hz' : τ z = ((y.toMul : (SeparableClosure L)ˣ) : SeparableClosure L) := by
    rwa [RingHom.algebraMap_toAlgebra, RingHom.coe_coe] at hz
  have hzn : z ^ n = 1 := τ.injective <|
    (map_pow τ z n).trans <| (hz'.symm ▸ hy).trans (map_one τ).symm
  exact ⟨.ofMul (rootsOfUnity.mkOfPowEq z hzn),
    Additive.toMul.injective (Subtype.ext (Units.ext (by simpa using hz')))⟩

variable {n} in
/-- Base change of Kummer coefficients commutes with the power maps `μₙ → μₘ` for `m ∣ n`. -/
theorem kummerCoeffBaseChange_kummerCoeffPow {m : ℕ} (h : m ∣ n) (x : KummerCoeff K n) :
    kummerCoeffBaseChange m τ (kummerCoeffPow K h x) =
      kummerCoeffPow L h (kummerCoeffBaseChange n τ x) := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp

variable {n} in
/-- Base change on Kummer coefficients followed by inclusion into a multiple of the exponent. -/
def kummerCoeffBaseChangeOfDvd {m : ℕ} (h : m ∣ n) : KummerCoeff K m →+ KummerCoeff L n :=
  ((Subgroup.inclusion (rootsOfUnity_le_of_dvd h)).toAdditive).comp (kummerCoeffBaseChange m τ)

variable {n} in
/-- On underlying units, base change to a multiple of the exponent applies the embedding. -/
@[simp]
theorem toMul_kummerCoeffBaseChangeOfDvd {m : ℕ} (h : m ∣ n) (x : KummerCoeff K m) :
    ((kummerCoeffBaseChangeOfDvd τ h x).toMul : (SeparableClosure L)ˣ) =
      Units.map (τ : SeparableClosure K →* SeparableClosure L) x.toMul :=
  (rfl)

/-- When the exponents agree, the divisible-exponent map is the fixed-exponent base change. -/
@[simp]
theorem kummerCoeffBaseChangeOfDvd_refl :
    kummerCoeffBaseChangeOfDvd τ (dvd_refl n) = kummerCoeffBaseChange n τ := by
  refine AddMonoidHom.ext fun x ↦ Additive.toMul.injective (Subtype.ext ?_)
  rw [toMul_kummerCoeffBaseChangeOfDvd, toMul_kummerCoeffBaseChange]

variable {n} in
/-- Base change to a multiple of the exponent is equivariant along the induced Galois map. -/
@[simp]
theorem kummerCoeffBaseChangeOfDvd_smul {m : ℕ} (h : m ∣ n) (g : AbsoluteGaloisGroup L)
    (x : KummerCoeff K m) :
    kummerCoeffBaseChangeOfDvd τ h (absoluteGaloisGroupMap τ g • x) =
      g • kummerCoeffBaseChangeOfDvd τ h x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  simp [absoluteGaloisGroupMap_commutes]

/-- Pullback transports the class of a chosen Kummer cocycle to the class of its
transported root. This statement does not require the exponent to be invertible. -/
theorem explicitMap1_kummerCocycleClass {a : Kˣ} {α : (SeparableClosure K)ˣ}
    (hα : α ^ n = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a) :
    explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
      (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ)
      (kummerCocycleClass hα) = kummerCocycleClass (a := Units.map (algebraMap K L : K →* L) a)
        (α := Units.map (τ : SeparableClosure K →* SeparableClosure L) α) (by
          rw [← map_pow, hα]
          apply Units.ext
          simp [← IsScalarTower.algebraMap_apply]) := by
  simp only [kummerCocycleClass_def, H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk]
  congr 1
  apply Subtype.ext
  funext g
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  simp [cocyclesMap1_apply, absoluteGaloisGroupMap_commutes]

/-- Pullback along an arbitrary field extension carries a Kummer class to the Kummer class
of the image of its unit. -/
theorem explicitMap1_kummerMap (hn : IsUnit (n : K)) (a : Kˣ) :
    explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
      (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ)
      (kummerMap K n hn a).toAdd =
        (kummerMap L n (by simpa using hn.map (algebraMap K L))
          (Units.map (algebraMap K L : K →* L) a)).toAdd := by
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap K L)
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hn a
  rw [kummerMap_eq_kummerCocycleClass hn hα, explicitMap1_kummerCocycleClass n τ hα,
    ← kummerMap_eq_kummerCocycleClass hnL]

/-- **The Kummer isomorphism is natural for pullback along an arbitrary field extension**:
pullback along `τ : Kˢ → Lˢ` corresponds under the Kummer isomorphisms to the map of power classes
`Kˣ ⧸ (Kˣ)ⁿ → Lˣ ⧸ (Lˣ)ⁿ` induced by `K → L`. -/
theorem explicitMap1_kummerIso (hn : IsUnit (n : K)) (x : powerClassQuotient Kˣ n) :
    explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
      (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ)
      (kummerIso K n hn x).toAdd =
        (kummerIso L n (by simpa using hn.map (algebraMap K L))
          (powerClassMap n (Units.map (algebraMap K L : K →* L)) x)).toAdd := by
  induction x using QuotientGroup.induction_on with
  | H a => rw [kummerIso_mk, powerClassMap_mk, kummerIso_mk, explicitMap1_kummerMap]

end BaseChange

/-- **The canonical Kummer map is natural for pullback along a field extension** `L/K`: the map of
continuous cohomology induced by `τ : Kˢ → Lˢ` carries the Kummer class of `a ∈ Kˣ` to the Kummer
class of the image of `a` in `Lˣ`. -/
theorem resMap_kummerCoeffBaseChange_kummerMapCanonical {K L : Type u} [Field K] [Field L]
    [Algebra K L] {n : ℕ}
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (hn : IsUnit (n : K)) (a : Kˣ) :
    -- the codomain of the coercion is written out: leaving it to unification is very slow
    _root_.ContinuousCohomology.resMap (absoluteGaloisGroupMap τ)
        (ofDiscreteModulePair
          (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K)
          (kummerCoeffBaseChange n τ).toIntLinearMap (kummerCoeffBaseChange_smul n τ)) 1
        (kummerMapCanonical K n hn a).toAdd =
      (kummerMapCanonical L n (by simpa using hn.map (algebraMap K L))
        (Units.map (algebraMap K L : K →* L) a)).toAdd :=
  (resMap_kummerMapCanonical_eq_iff hn _ _ _ (kummerCoeffBaseChange_smul n τ) a _).2
    (explicitMap1_kummerMap n τ hn a)

/-! ### Corestriction along a finite extension, and the norm -/

section Corestriction

variable (L : Type*) [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)

/-- **The Kummer coefficients of `L` as Kummer coefficients of `K`**, along a `K`-embedding
`σ : L →ₐ[K] Kˢ`: the chosen identification `separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ` read on
the `n`th roots of unity. It inverts `TauCeti.kummerCoeffMap`
(`TauCeti.kummerCoeffMapSymm_kummerCoeffMap`) and is the coefficient leg of corestriction, as
`kummerCoeffMap` is the coefficient leg of restriction. -/
def kummerCoeffMapSymm : KummerCoeff L n →+ KummerCoeff K n :=
  (restrictRootsOfUnity (separableClosureRingEquiv K L σ) n).toAdditive

/-- `kummerCoeffMapSymm` applies the identification of separable closures to a root of unity. -/
@[simp]
theorem toMul_kummerCoeffMapSymm (y : KummerCoeff L n) :
    ((kummerCoeffMapSymm K n L σ y).toMul : (SeparableClosure K)ˣ) =
      Units.map (separableClosureRingEquiv K L σ).toMonoidHom y.toMul :=
  (rfl)

/-- The two coefficient identifications of `TauCeti.kummerRes` and of `TauCeti.kummerCor` are
inverse to each other. -/
@[simp]
theorem kummerCoeffMapSymm_kummerCoeffMap (x : KummerCoeff K n) :
    kummerCoeffMapSymm K n L σ (kummerCoeffMap K n L σ x) = x :=
  Additive.toMul.injective <| Subtype.ext <| Units.ext <| by simp

/-- The two coefficient identifications of `TauCeti.kummerRes` and of `TauCeti.kummerCor` are
inverse to each other. -/
@[simp]
theorem kummerCoeffMap_kummerCoeffMapSymm (y : KummerCoeff L n) :
    kummerCoeffMap K n L σ (kummerCoeffMapSymm K n L σ y) = y :=
  Additive.toMul.injective <| Subtype.ext <| Units.ext <| by simp

/-- **`kummerCoeffMapSymm` is equivariant** along the inverse of `G_L ≃ₜ* Gal(Kˢ/σ(L))`: an
automorphism `h` of `Kˢ` fixing `σ(L)` acts on `μₙ(Lˢ)` through its preimage in `G_L`. This is
the compatible pair corestriction along `L/K` is assembled from. -/
@[simp↓]
theorem kummerCoeffMapSymm_smul (h : ↥σ.fieldRange.fixingSubgroup) (y : KummerCoeff L n) :
    kummerCoeffMapSymm K n L σ
        ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm.toContinuousMonoidHom h • y) =
      h • kummerCoeffMapSymm K n L σ y :=
  Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
    simp [Subgroup.smul_def]

/-- The coefficient maps commute with the inclusion `μₙ ↪ (Kˢ)ˣ` of the Kummer sequence. -/
@[simp]
theorem unitsCoeffMapSymm_kummerCoeffIncl (y : KummerCoeff L n) :
    unitsCoeffMapSymm K L σ (kummerCoeffIncl L n y) =
      kummerCoeffIncl K n (kummerCoeffMapSymm K n L σ y) :=
  Additive.toMul.injective <| Units.ext <| by simp

variable [FiniteDimensional K L]

/-- **Degree-zero corestriction on the invariants of `(Kˢ)ˣ` is the norm of `L/K`** (NSW, Ch. I
§5): corestriction from `Gal(Kˢ/σ(L))` to `G_K` sends the invariant `σ b` of a unit `b ∈ Lˣ` to the
image of `N_{L/K} b`. -/
theorem explicitCor0_embeddedUnitsInvariants (b : Lˣ) :
    explicitCor0 (AbsoluteGaloisGroup K) (UnitsCoeff K) σ.fieldRange.fixingSubgroup
        (embeddedUnitsInvariants K L σ b) =
      baseUnitsEquivInvariants K (Additive.ofMul (Algebra.normUnits K b)) := by
  refine Subtype.ext <| Additive.toMul.injective <| Units.ext ?_
  -- corestriction is the sum over a transversal, which on `σ b` is the product of its conjugates
  simp only [coe_explicitCor0, toMul_sum, Additive.toMul_smul, AlgEquiv.smul_units_def]
  -- and that product is the image of `N_{L/K} b`
  simpa using (algebraMap_norm_eq_prod_transversal K L σ Quotient.out Quotient.out_eq (b : L)).symm

/-- **Corestriction on the Kummer `H¹` along a `K`-embedding `σ : L →ₐ[K] Kˢ` of a finite
extension**, `H¹(G_L, μₙ) → H¹(G_K, μₙ)`: the transport along
`absoluteGaloisGroupEquivFixingSubgroup K L σ : G_L ≃ₜ* Gal(Kˢ/σ(L))` with the coefficient
identification `kummerCoeffMapSymm`, followed by corestriction from the open subgroup
`Gal(Kˢ/σ(L))`, whose index is `[L : K]`. Finiteness of `L/K` is what makes that corestriction
exist; restriction (`TauCeti.kummerRes`) needs none. Written multiplicatively, like
`TauCeti.kummerIso`. -/
def kummerCor :
    Multiplicative (H1 (AbsoluteGaloisGroup L) (KummerCoeff L n)) →*
      Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :=
  AddMonoidHom.toMultiplicative <|
    (explicitCor1 (AbsoluteGaloisGroup K) (KummerCoeff K n) σ.fieldRange.fixingSubgroup
      (isOpen_fixingSubgroup_fieldRange K L σ)).comp
      (explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥σ.fieldRange.fixingSubgroup
        (KummerCoeff K n)
        (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm.toContinuousMonoidHom
        (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
        (kummerCoeffMapSymm_smul K n L σ))

/-- `kummerCor` transports a class to the subgroup fixing `σ(L)` and corestricts it to `G_K`. -/
theorem toAdd_kummerCor (y : Multiplicative (H1 (AbsoluteGaloisGroup L) (KummerCoeff L n))) :
    (kummerCor K n L σ y).toAdd =
      explicitCor1 (AbsoluteGaloisGroup K) (KummerCoeff K n) σ.fieldRange.fixingSubgroup
        (isOpen_fixingSubgroup_fieldRange K L σ)
        (explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥σ.fieldRange.fixingSubgroup
          (KummerCoeff K n)
          (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm.toContinuousMonoidHom
          (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
          (kummerCoeffMapSymm_smul K n L σ) y.toAdd) :=
  (rfl)

/-- **Corestriction of a Kummer class along a field extension**: for a `K`-embedding
`σ : L →ₐ[K] Kˢ` of a finite extension, corestriction `H¹(G_L, μₙ) → H¹(G_K, μₙ)` sends the
Kummer class of `b ∈ Lˣ` to the Kummer class of its norm `N_{L/K} b ∈ Kˣ`. -/
@[simp↓]
theorem kummerCor_kummerMap (hn : IsUnit (n : L)) (b : Lˣ) :
    kummerCor K n L σ (kummerMap L n hn b) =
      kummerMap K n (isUnit_natCast_of_isUnit_natCast (algebraMap K L) hn)
        (Algebra.normUnits K b) := by
  refine Multiplicative.toAdd.injective ?_
  -- naturality of `δ⁰` along the transport to `Gal(Kˢ/σ(L))`, then `cor ∘ δ⁰ = δ⁰ ∘ cor⁰` and
  -- `cor⁰ = N_{L/K}`; `simp`, not `rw`: each `rw` step re-type-checks its motive over this goal
  simp [toAdd_kummerCor, (kummerShortExact L n hn).explicitDelta0_naturality
      ((kummerShortExact K n (isUnit_natCast_of_isUnit_natCast (algebraMap K L) hn)).restrict
        σ.fieldRange.fixingSubgroup)
      (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm.toContinuousMonoidHom
      (kummerCoeffMapSymm K n L σ) (unitsCoeffMapSymm K L σ) (unitsCoeffMapSymm K L σ)
      (kummerCoeffMapSymm_smul K n L σ) (unitsCoeffMapSymm_smul K L σ) (by simp) (by simp)
      (baseUnitsEquivInvariants L (Additive.ofMul b)) (embeddedUnitsInvariants K L σ b)
      (unitsCoeffMapSymm_coe_baseUnitsEquivInvariants K L σ (.ofMul b)).symm,
    explicitCor0_embeddedUnitsInvariants]

/-- **The norm square of the Kummer isomorphism** (NSW, the display after (6.2.1)): for a
`K`-embedding `σ : L →ₐ[K] Kˢ` of a finite extension, corestriction `H¹(G_L, μₙ) → H¹(G_K, μₙ)`
corresponds under the Kummer isomorphisms to the map of power classes
`Lˣ ⧸ (Lˣ)ⁿ → Kˣ ⧸ (Kˣ)ⁿ` induced by the norm `N_{L/K}`. -/
@[simp↓]
theorem kummerIso_norm (hn : IsUnit (n : L)) (x : powerClassQuotient Lˣ n) :
    kummerCor K n L σ (kummerIso L n hn x) =
      kummerIso K n (isUnit_natCast_of_isUnit_natCast (algebraMap K L) hn)
        (powerClassMap n (Algebra.normUnits K) x) := by
  induction x using QuotientGroup.induction_on with
  | H b => rw [kummerIso_mk, powerClassMap_mk, kummerIso_mk, kummerCor_kummerMap]

end Corestriction

end TauCeti
