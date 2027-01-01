/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
public import TauCeti.RingTheory.RootsOfUnity.Action
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.RootsOfUnity.ZMod
-- Non-public: the roots of unity of a separably closed field are used only inside a proof.
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
-- Non-public: the nonvanishing of `n` in `Kˢ` is used only inside a proof.
import TauCeti.Algebra.Algebra.NatCast
-- Non-public: that units of `K` are fixed by `G_K` is used only inside proofs.
import TauCeti.Algebra.Algebra.Units.Action
-- Non-public: that fixed units of `Kˢ` come from units of `K` is used only inside a proof.
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.RingTheory.Invariant.Units

/-!
# The multiplicative coefficient modules of Galois cohomology

Galois cohomology takes its coefficients in discrete modules over `G_K = AbsoluteGaloisGroup K`,
the automorphism group of a separable closure `Kˢ`. This file fixes the two multiplicative
coefficient modules once and for all, written additively through `Additive` as Mathlib's
`Representation.ofMulDistribMulAction` does:

```text
UnitsCoeff K = Additive (Kˢ)ˣ,      KummerCoeff K n = Additive μₙ,
```

with `μₙ = rootsOfUnity n Kˢ`. Both are **discrete** `G_K`-modules: their point stabilizers are
open because every element of `Kˢ` is separable over `K`, hence lies in a finite subextension
(`Units.stabilizer_isOpen_of_isIntegral`). The action on `μₙ` is in general nontrivial, and the
Kummer isomorphism is false for the trivial action, so it is the module and not the abstract group
that is named here.

The two maps between them assemble the **Kummer sequence**

```text
1 ⟶ μₙ ⟶ (Kˢ)ˣ ⟶ (Kˢ)ˣ ⟶ 1
```

as a `TauCeti.ContCohomology.DiscreteShortExact`, so that the long exact sequence of continuous
cohomology applies to it verbatim. Exactness in the middle holds over any field and for any `n`;
surjectivity on the right is where `IsUnit (n : K)` enters, through the separability of `Xⁿ - a`
and the separable closedness of `Kˢ`.

Finally `TauCeti.baseUnitsEquivInvariants` identifies `H⁰(G_K, (Kˢ)ˣ)` with `Kˣ`. These are not
the same Lean type — the invariants are an additive subgroup of `Additive (Kˢ)ˣ` — so what is
supplied is the canonical isomorphism and not an equality. Using the **separable** closure is
essential: for imperfect `K` the fixed field of the automorphism group of an algebraic closure is
the purely inseparable closure of `K` and not `K` itself
(`TauCeti.mem_perfectClosure_iff_fixed`), so the invariants of the units of an algebraic closure
are strictly larger than `Kˣ`.

## Main definitions

* `TauCeti.UnitsCoeff`, `TauCeti.KummerCoeff`: the two coefficient modules, with their discrete
  topologies.
* `TauCeti.kummerCoeffAddEquivZMod`: an additive isomorphism `μₙ ≃ ℤ/nℤ`, for `n` invertible in
  `K`.
* `TauCeti.kummerCoeffIncl`, `TauCeti.unitsCoeffPow`: the inclusion `μₙ ↪ (Kˢ)ˣ` and the `n`-th
  power map, the two maps of the Kummer sequence.
* `TauCeti.kummerShortExact`: the Kummer sequence as a short exact sequence of discrete
  `G_K`-modules.
* `TauCeti.baseUnitsEquivInvariants`: the isomorphism `Kˣ ≅ H⁰(G_K, (Kˢ)ˣ)`.
* `TauCeti.embeddedUnitsInvariants`: for a `K`-embedding `σ : L →ₐ[K] Kˢ`, a unit `b` of `L` as
  the invariant `σ b` of `(Kˢ)ˣ` under the subgroup of `G_K` fixing `σ(L)`. On the image of a
  unit of `K` it is `TauCeti.baseUnitsEquivInvariants`
  (`TauCeti.coe_embeddedUnitsInvariants_map_algebraMap`).
* `TauCeti.embeddedUnitsEquivInvariants`: the isomorphism `Lˣ ≅ H⁰(Gal(Kˢ/σ(L)), (Kˢ)ˣ)`.
  For normal `L/K` it intertwines the action of `σ.restrictNormalHom g` with that of `g`
  (`TauCeti.embeddedUnitsEquivInvariants_restrictNormalHom_smul`, with the `simp` form
  `TauCeti.coe_embeddedUnitsInvariants_map_restrictNormalHom`).
* `IsPrimitiveRoot.kummerCoeffTrivialization`: for a primitive `n`-th root of unity `ζ` of `K`, the
  `ℤ/n`-linear equivalence `ℤ/n ≃ μₙ`, `k ↦ ζ ^ k`.
* `IsPrimitiveRoot.zmodToKummerCoeff`, `IsPrimitiveRoot.zmodCoeffToUnits`: for a primitive `n`-th
  root of unity `ζ` of `K` and the trivial action on `ℤ/n`, the equivariant maps `ℤ/n → μₙ` and
  `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k`. The first is bijective
  (`IsPrimitiveRoot.zmodToKummerCoeff_bijective`).

## Main results

* `TauCeti.unitsCoeff_continuousSMul`, `TauCeti.kummerCoeff_continuousSMul`: the coefficients are
  discrete modules, that is, the action is continuous.
* `TauCeti.natCard_kummerCoeff`: `μₙ` has `n` elements, for `n` invertible in `K`.
* `TauCeti.finrank_kummerCoeff`: `μ_ℓ` is a line over `ℤ/ℓℤ` for `ℓ` invertible in `K`, so over
  `𝔽_ℓ` for a prime `ℓ`.
* `TauCeti.nonempty_zmodLinearEquiv_kummerCoeff`: `μₙ` is free of rank one over `ℤ/n`, for `n`
  invertible in `K`; `TauCeti.isEmpty_zmodLinearEquiv_kummerCoeff`: it is not if `n` is zero in
  `K`; `TauCeti.nonempty_zmodLinearEquiv_kummerCoeff_iff`: the two cases as an equivalence.
* `IsPrimitiveRoot.coe_toMul_kummerCoeffTrivialization_intCast`,
  `IsPrimitiveRoot.kummerCoeffTrivialization_symm_apply_of_eq_zpow`: the trivialization of `μₙ` by
  `ζ` sends `k` to `ζ ^ k`, and its inverse sends `ζ ^ k` to `k`.
* `IsPrimitiveRoot.mem_zmultiples_kummerCoeff`: a primitive `n`-th root of unity of `K` generates
  `μₙ`.
* `IsPrimitiveRoot.kummerCoeffTrivialization_pow`: the trivialization of `μₙ` by `ζ ^ u` is `u`
  times the one by `ζ`.
* `TauCeti.smul_kummerCoeff_eq_self`: the action on `μₙ` is trivial when `K` contains a primitive
  `n`th root of unity.
* `TauCeti.map_smul_kummerCoeff`: every homomorphism `μₙ → μₘ` is Galois equivariant when `n ≠ 0`.
* `TauCeti.mem_H0_unitsCoeff_iff`: a unit of `Kˢ` fixed by `G_K` comes from `Kˣ`.
* `TauCeti.baseRootsOfUnityEquivInvariants`: the roots of unity of `K` identify with the
  Galois invariants of the roots of unity of `Kˢ`.
* `TauCeti.mem_H0_fixingSubgroup_unitsCoeff_iff`: a unit of `Kˢ` fixed by the subgroup fixing
  `σ(L)` comes from `Lˣ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1) and the
  display following it, for the Kummer sequence and the invariants of `(Kˢ)ˣ`.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable (K : Type*) [Field K]

/-! ### The units of the separable closure -/

/-- The multiplicative coefficient module of Galois cohomology: the units of a separable closure
of `K`, written additively. This is the module Hilbert 90 and the cohomological Brauer group are
stated at, and `KummerCoeff K n` is its `n`-torsion submodule. -/
abbrev UnitsCoeff : Type _ := Additive (SeparableClosure K)ˣ

instance : TopologicalSpace (UnitsCoeff K) := ⊥

instance : DiscreteTopology (UnitsCoeff K) := ⟨rfl⟩

/-- **`(Kˢ)ˣ` is a discrete `G_K`-module**: every unit of `Kˢ` is separable over `K`, so it lies
in a finite subextension and its stabilizer is open. -/
instance unitsCoeff_continuousSMul : ContinuousSMul (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    x.toMul.stabilizer_isOpen_of_isIntegral (Algebra.IsIntegral.isIntegral _)

/-! ### The roots of unity -/

/-- The Kummer coefficient module: the `n`-th roots of unity in a separable closure of `K`,
written additively. The `G_K`-action on `μₙ` is in general nontrivial and the Kummer isomorphism
depends on it, so the coefficients are fixed as this module rather than as an abstract cyclic
group. -/
abbrev KummerCoeff (n : ℕ) : Type _ := Additive (rootsOfUnity n (SeparableClosure K))

variable (n : ℕ)

instance : TopologicalSpace (KummerCoeff K n) := ⊥

instance : DiscreteTopology (KummerCoeff K n) := ⟨rfl⟩

variable {K n} in
/-- Two Kummer coefficients are equal as soon as their underlying elements of the separable
closure are. -/
@[ext]
theorem KummerCoeff.ext {x y : KummerCoeff K n}
    (h : ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      ((y.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) : x = y :=
  Additive.toMul.injective <| rootsOfUnity.coe_injective h

/-- **`μₙ` is a discrete `G_K`-module**: the stabilizer of a root of unity is the stabilizer of
the underlying unit of `Kˢ`, which is open. -/
instance kummerCoeff_continuousSMul :
    ContinuousSMul (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert Units.stabilizer_isOpen_of_isIntegral (x.toMul : (SeparableClosure K)ˣ)
      (Algebra.IsIntegral.isIntegral (R := K) _) using 2
    ext σ
    refine ⟨fun h => ?_, fun h => Additive.toMul.injective (Subtype.ext (by simpa using h))⟩
    simpa using
      congrArg (fun v : KummerCoeff K n => (v.toMul : (SeparableClosure K)ˣ)) h

variable {K n} in
/-- **`G_K` acts trivially on `μₙ` when `K` contains a primitive `n`th root of unity `ζ`**: every
`n`th root of unity of `Kˢ` is then a power of `ζ`, which `G_K` fixes. -/
theorem smul_kummerCoeff_eq_self [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n) : g • x = x := by
  have hζs := (hζ.map_of_injective (algebraMap K (SeparableClosure K)).injective).isUnit_unit
    (NeZero.ne n)
  obtain ⟨i, -, hi⟩ := hζs.eq_pow_of_mem_rootsOfUnity x.toMul.property
  have hx : (((x.toMul : rootsOfUnity n (SeparableClosure K)) : (SeparableClosure K)ˣ) :
      SeparableClosure K) = algebraMap K _ ζ ^ i := by
    rw [← hi, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  refine KummerCoeff.ext ?_
  simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass]
  rw [hx, map_pow, AlgEquiv.commutes]

variable {K n} in
/-- **`μₙ` has `n` elements** for `n` invertible in `K`. -/
theorem natCard_kummerCoeff (hn : IsUnit (n : K)) : Nat.card (KummerCoeff K n) = n := by
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast K
  exact (Nat.card_congr Additive.toMul).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n)

variable {K n} in
/-- **`μₙ` is cyclic of order `n`** for `n` invertible in `K`: the `n`th roots of unity of `Kˢ`
are additively isomorphic to `ℤ/nℤ`. The isomorphism is not canonical; it amounts to a choice of
primitive `n`th root of unity in `Kˢ`. -/
def kummerCoeffAddEquivZMod (hn : IsUnit (n : K)) : KummerCoeff K n ≃+ ZMod n :=
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast K
  addEquivOfAddCyclicCardEq <| by rw [Nat.card_zmod, natCard_kummerCoeff hn]

variable {K n} in
/-- **In characteristic `n` there are no nontrivial `n`-th roots of unity**: the Kummer coefficient
module `μₙ(Kˢ)` is trivial for a prime `n` with `CharP K n`. -/
theorem subsingleton_kummerCoeff_of_charP [Fact n.Prime] [CharP K n] :
    Subsingleton (KummerCoeff K n) := by
  have : CharP (SeparableClosure K) n :=
    charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective n
  have : ExpChar (SeparableClosure K) n := ExpChar.prime Fact.out
  refine ⟨fun x y ↦ ?_⟩
  have h1 (z : KummerCoeff K n) : z = 0 := by
    have hz : (z.toMul : (SeparableClosure K)ˣ) ∈
        rootsOfUnity (n ^ 1 * 1) (SeparableClosure K) := by simp
    rw [mem_rootsOfUnity_prime_pow_mul_iff (SeparableClosure K) n 1 1, rootsOfUnity_one,
      Subgroup.mem_bot] at hz
    exact Additive.toMul.injective (Subtype.ext hz)
  rw [h1 x, h1 y]

variable {K} in
/-- **`μ_ℓ` is a line over `ℤ/ℓℤ`** for `ℓ` invertible in `K`, in particular a line over `𝔽_ℓ` for
a prime `ℓ`. -/
theorem finrank_kummerCoeff {ℓ : ℕ} (hℓ : IsUnit (ℓ : K)) :
    Module.finrank (ZMod ℓ) (KummerCoeff K ℓ) = 1 := by
  rw [((kummerCoeffAddEquivZMod hℓ).toLinearEquiv (ZMod.map_smul _)).finrank_eq]
  exact CommSemiring.finrank_self _

variable {K n} in
/-- **`μₙ` is free of rank one over `ℤ/n`** for `n` invertible in `K`. -/
instance nonempty_zmodLinearEquiv_kummerCoeff [NeZero (n : K)] :
    Nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :=
  ⟨(kummerCoeffAddEquivZMod (NeZero.ne (n : K)).isUnit).symm.toLinearEquiv (ZMod.map_smul _)⟩

/-! ### The two maps of the Kummer sequence -/

/-- The inclusion `μₙ ↪ (Kˢ)ˣ`, the left-hand map of the Kummer sequence. -/
def kummerCoeffIncl : KummerCoeff K n →+ UnitsCoeff K :=
  MonoidHom.toAdditive (rootsOfUnity n (SeparableClosure K)).subtype

@[simp]
theorem toMul_kummerCoeffIncl (x : KummerCoeff K n) :
    (kummerCoeffIncl K n x).toMul = (x.toMul : (SeparableClosure K)ˣ) :=
  (rfl)

@[simp]
theorem kummerCoeffIncl_equivariant (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n) :
    kummerCoeffIncl K n (g • x) = g • kummerCoeffIncl K n x :=
  Additive.toMul.injective (by simp)

/-- The inclusion `μₙ ↪ (Kˢ)ˣ` as an equivariant additive homomorphism over `G_K`. -/
def kummerCoeffInclHom : KummerCoeff K n →+[AbsoluteGaloisGroup K] UnitsCoeff K :=
  { kummerCoeffIncl K n with map_smul' := kummerCoeffIncl_equivariant K n }

/-- The additive homomorphism underlying `kummerCoeffInclHom` is `kummerCoeffIncl`. -/
@[simp]
theorem kummerCoeffInclHom_toAddMonoidHom :
    (kummerCoeffInclHom K n).toAddMonoidHom = kummerCoeffIncl K n :=
  (rfl)

/-- The equivariant Kummer inclusion acts by the roots-of-unity inclusion. -/
@[simp]
theorem kummerCoeffInclHom_apply (x : KummerCoeff K n) :
    kummerCoeffInclHom K n x = kummerCoeffIncl K n x :=
  (rfl)

theorem kummerCoeffIncl_injective : Function.Injective (kummerCoeffIncl K n) := fun x y h =>
  Additive.toMul.injective <| Subtype.ext <| by
    simpa only [toMul_kummerCoeffIncl] using congrArg Additive.toMul h

/-- The `n`-th power map on `(Kˢ)ˣ`, the right-hand map of the Kummer sequence. In additive
notation it is multiplication by `n`, which is `TauCeti.unitsCoeffPow_eq_nsmul`. -/
def unitsCoeffPow : UnitsCoeff K →+ UnitsCoeff K :=
  MonoidHom.toAdditive (powMonoidHom n)

@[simp]
theorem toMul_unitsCoeffPow (x : UnitsCoeff K) :
    (unitsCoeffPow K n x).toMul = x.toMul ^ n :=
  (rfl)

theorem unitsCoeffPow_eq_nsmul (x : UnitsCoeff K) : unitsCoeffPow K n x = n • x :=
  Additive.toMul.injective <| by simp [toMul_nsmul]

@[simp]
theorem unitsCoeffPow_equivariant (g : AbsoluteGaloisGroup K) (x : UnitsCoeff K) :
    unitsCoeffPow K n (g • x) = g • unitsCoeffPow K n x :=
  Additive.toMul.injective <| by simp [smul_pow']

/-- **Exactness of the Kummer sequence in the middle**: a unit of `Kˢ` has trivial `n`-th power
exactly when it is an `n`-th root of unity. This holds over any field and for every `n`. -/
theorem kummerSequence_exact : Function.Exact (kummerCoeffIncl K n) (unitsCoeffPow K n) := by
  intro x
  refine ⟨fun hx => ⟨Additive.ofMul ⟨x.toMul, ?_⟩, Additive.toMul.injective (by simp)⟩, ?_⟩
  · simpa only [mem_rootsOfUnity, toMul_unitsCoeffPow, toMul_zero] using
      congrArg Additive.toMul hx
  · rintro ⟨y, rfl⟩
    exact Additive.toMul.injective <| by
      simpa only [toMul_unitsCoeffPow, toMul_kummerCoeffIncl, toMul_zero] using
        (mem_rootsOfUnity n _).1 y.toMul.property

variable {K n} in
/-- **Every homomorphism `μₙ → μₘ` is Galois equivariant** when `n ≠ 0`: a Galois automorphism acts
on `μₙ` as a power map, and the values of the homomorphism are `n`-th roots of unity. -/
theorem map_smul_kummerCoeff [NeZero n] {m : ℕ} (φ : KummerCoeff K n →+ KummerCoeff K m)
    (g : AbsoluteGaloisGroup K) (x : KummerCoeff K n) : φ (g • x) = g • φ x :=
  congrArg Additive.ofMul <|
    rootsOfUnity.map_smul_of_isCyclic (MonoidHom.toAdditive.symm φ) g x.toMul

/-- **The `n`-th power map on the units of a separable closure is surjective** when `n` is
invertible in `K`: `Xⁿ - a` is then separable, and `Kˢ` is separably closed. -/
theorem unitsCoeffPow_surjective (hn : IsUnit (n : K)) :
    Function.Surjective (unitsCoeffPow K n) := by
  have hn0 : (n : SeparableClosure K) ≠ 0 := hn.natCast_ne_zero_of_algebra
  have hn' : n ≠ 0 := by rintro rfl; simp at hn0
  have : NeZero (n : SeparableClosure K) := ⟨hn0⟩
  intro x
  obtain ⟨z, hz⟩ :=
    IsSepClosed.exists_pow_nat_eq ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) n
  have hz0 : z ≠ 0 := fun h => x.toMul.ne_zero (by rw [← hz, h, zero_pow hn'])
  refine ⟨Additive.ofMul (Units.mk0 z hz0), Additive.toMul.injective (Units.ext ?_)⟩
  simpa using hz

variable {K n} in
/-- **`μₙ` is not free of rank one over `ℤ/n`** when `n` is zero in `K`. Hence there is no
trivialization of `μₙ`, and the finite Tate twists `ℤ/n(j)` are zero. -/
theorem isEmpty_zmodLinearEquiv_kummerCoeff (hn : (n : K) = 0) :
    IsEmpty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) := by
  refine ⟨fun e ↦ ?_⟩
  obtain rfl | hn0 := eq_or_ne n 0
  · -- every unit is a square or every unit is a cube, but a generator of `ℤ` is no proper multiple
    obtain ⟨m, hm, hm0⟩ : ∃ m : ℕ, 2 ≤ m ∧ (m : K) ≠ 0 := by
      by_cases h2 : ((2 : ℕ) : K) = 0
      · refine ⟨3, by norm_num, fun h3 ↦ one_ne_zero (α := K) ?_⟩
        push_cast at h2 h3
        linear_combination h3 - h2
      · exact ⟨2, le_rfl, h2⟩
    obtain ⟨z, hz⟩ := unitsCoeffPow_surjective K m hm0.isUnit (kummerCoeffIncl K 0 (e 1))
    let y : KummerCoeff K 0 := Additive.ofMul ⟨z.toMul, by simp⟩
    have hy : m • y = e 1 := kummerCoeffIncl_injective K 0 <| by
      rw [map_nsmul, ← hz, unitsCoeffPow_eq_nsmul]
      exact congrArg (m • ·) (Additive.toMul.injective (toMul_kummerCoeffIncl K 0 y))
    have h1 : (m : ZMod 0) * e.symm y = 1 := by
      rw [← nsmul_eq_mul]
      exact (map_nsmul e.symm m y).symm.trans (by rw [hy, LinearEquiv.symm_apply_apply])
    have := (Nat.coprime_zero_right m).1 ((ZMod.isUnit_iff_coprime m 0).1 (.of_mul_eq_one _ h1))
    omega
  · -- a generator of `μₙ` is a primitive `n`-th root of unity, so `n` is not zero in `K`
    have : NeZero n := ⟨hn0⟩
    have ho : orderOf (((e 1).toMul : (SeparableClosure K)ˣ) : SeparableClosure K) = n := by
      rw [orderOf_units, Subgroup.orderOf_coe, ← addOrderOf_ofMul_eq_orderOf, ofMul_toMul]
      exact (addOrderOf_injective e.toAddMonoidHom e.injective 1).trans (ZMod.addOrderOf_one n)
    have h : NeZero ((n : ℕ) : SeparableClosure K) := (IsPrimitiveRoot.iff_orderOf.2 ho).neZero'
    exact h.out (by rw [← map_natCast (algebraMap K (SeparableClosure K)), hn, map_zero])

variable {K n} in
/-- **`μₙ` is free of rank one over `ℤ/n`** exactly when `n` is invertible in `K`. -/
theorem nonempty_zmodLinearEquiv_kummerCoeff_iff :
    Nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) ↔ (n : K) ≠ 0 :=
  ⟨fun ⟨e⟩ hn ↦ (isEmpty_zmodLinearEquiv_kummerCoeff hn).false e, fun hn ↦
    have : NeZero (n : K) := ⟨hn⟩
    nonempty_zmodLinearEquiv_kummerCoeff⟩

variable {K} in
instance isEmpty_zmodLinearEquiv_kummerCoeff_zero :
    IsEmpty (ZMod 0 ≃ₗ[ZMod 0] KummerCoeff K 0) :=
  isEmpty_zmodLinearEquiv_kummerCoeff Nat.cast_zero

variable {K n} in
/-- `(Kˢ)ˣ` is an `n`-divisible group when `n` is invertible in `K`: this is
`TauCeti.unitsCoeffPow_surjective` in additive notation. -/
theorem nsmul_unitsCoeff_surjective (hn : IsUnit (n : K)) :
    Function.Surjective fun x : UnitsCoeff K ↦ n • x := by
  simpa only [← unitsCoeffPow_eq_nsmul] using unitsCoeffPow_surjective K n hn

/-- **The Kummer sequence** `1 → μₙ → (Kˢ)ˣ → (Kˢ)ˣ → 1` of discrete `G_K`-modules, for `n`
invertible in `K` (NSW (6.2.1)). It is the datum the long exact sequence of continuous cohomology
is applied to, and its degree-zero connecting map is the Kummer map. -/
def kummerShortExact (hn : IsUnit (n : K)) :
    DiscreteShortExact (AbsoluteGaloisGroup K) (KummerCoeff K n) (UnitsCoeff K)
      (UnitsCoeff K) where
  incl := kummerCoeffIncl K n
  proj := unitsCoeffPow K n
  incl_equivariant := kummerCoeffIncl_equivariant K n
  proj_equivariant := unitsCoeffPow_equivariant K n
  incl_injective := kummerCoeffIncl_injective K n
  proj_surjective := unitsCoeffPow_surjective K n hn
  exact := kummerSequence_exact K n

@[simp]
theorem kummerShortExact_incl (hn : IsUnit (n : K)) :
    (kummerShortExact K n hn).incl = kummerCoeffIncl K n :=
  (rfl)

/-- The equivariant inclusion of the Kummer sequence is the canonical Kummer inclusion. -/
@[simp]
theorem kummerShortExact_inclDistribMulActionHom (hn : IsUnit (n : K)) :
    (kummerShortExact K n hn).inclDistribMulActionHom = kummerCoeffInclHom K n := by
  ext x
  rw [DiscreteShortExact.inclDistribMulActionHom_apply, kummerShortExact_incl,
    kummerCoeffInclHom_apply]

@[simp]
theorem kummerShortExact_proj (hn : IsUnit (n : K)) :
    (kummerShortExact K n hn).proj = unitsCoeffPow K n :=
  (rfl)

/-! ### The invariants of the units -/

variable {K}

/-- A unit of `Kˢ` is fixed by `g ∈ G_K` in the coefficient module `(Kˢ)ˣ` exactly when it is fixed
as an element of `Kˢ`. -/
theorem unitsCoeff_smul_eq_self_iff {g : AbsoluteGaloisGroup K} {x : UnitsCoeff K} :
    g • x = x ↔ g ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) = x.toMul := by
  rw [← AlgEquiv.coe_toMul_smul, Units.val_inj, Additive.toMul.injective.eq_iff]

/-- If `g x / x` is an `n`-th root of unity, then `g` fixes `x ^ n`. -/
theorem smul_nsmul_eq_self_of_smul_sub_eq_kummerCoeffIncl {n : ℕ} {g : AbsoluteGaloisGroup K}
    {x : UnitsCoeff K} {ζ : KummerCoeff K n} (h : g • x - x = kummerCoeffIncl K n ζ) :
    g • n • x = n • x := by
  rw [← sub_eq_zero, smul_comm, ← nsmul_sub, h, ← map_nsmul, ZModModule.char_nsmul_eq_zero,
    map_zero]

/-- **A unit of `Kˢ` fixed by the whole Galois group comes from `Kˣ`.** This is the fixed-field
theorem for the separable closure read on units
(`TauCeti.Algebra.IsInvariant.exists_unitsMap_eq`). -/
theorem mem_H0_unitsCoeff_iff {u : UnitsCoeff K} :
    u ∈ H0 (AbsoluteGaloisGroup K) (UnitsCoeff K) ↔
      ∃ a : Kˣ, Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a = u.toMul := by
  rw [FixedPoints.mem_addSubgroup]
  refine ⟨fun hu => ?_, ?_⟩
  · exact Algebra.IsInvariant.exists_unitsMap_eq (G := AbsoluteGaloisGroup K) fun σ ↦ by
      simpa using congrArg (fun v : UnitsCoeff K ↦ (v.toMul : SeparableClosure K)) (hu σ)
  · rintro ⟨a, ha⟩ σ
    refine Additive.toMul.injective ?_
    rw [Additive.toMul_smul, ← ha, RingHom.toMonoidHom_eq_coe, AlgEquiv.smul_units_map_algebraMap]

variable (K)

/-- **The invariants of `(Kˢ)ˣ` are the units of `K`**, that is `H⁰(G_K, (Kˢ)ˣ) ≅ Kˣ`. The two
sides are different Lean types, so this canonical isomorphism — and not an equality — is what a
cohomological construction starting from `Kˣ` goes through, the Kummer map among them. -/
def baseUnitsEquivInvariants :
    Additive Kˣ ≃+ H0 (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
  AddEquiv.ofBijective
    ((MonoidHom.toAdditive
      (Units.map (algebraMap K (SeparableClosure K)).toMonoidHom)).codRestrict _
        fun a => mem_H0_unitsCoeff_iff.2 ⟨a.toMul, rfl⟩)
    ⟨fun x y h => Additive.toMul.injective <| Units.ext <|
        (algebraMap K (SeparableClosure K)).injective <|
          congrArg (fun v : H0 (AbsoluteGaloisGroup K) (UnitsCoeff K) =>
            (((v : UnitsCoeff K).toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) h,
      fun u => by
        obtain ⟨a, ha⟩ := mem_H0_unitsCoeff_iff.1 u.property
        exact ⟨Additive.ofMul a, Subtype.ext (Additive.toMul.injective ha)⟩⟩

@[simp]
theorem toMul_coe_baseUnitsEquivInvariants (a : Additive Kˣ) :
    ((baseUnitsEquivInvariants K a : UnitsCoeff K).toMul : (SeparableClosure K)ˣ) =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a.toMul :=
  (rfl)

/-! ### The invariants of the roots of unity -/

variable {K} (n : ℕ)

/-- A root of unity of the separable closure is fixed by `G_K` exactly when it comes from
an `n`-th root of unity of the base field. No invertibility hypothesis on `n` is needed. -/
theorem mem_H0_kummerCoeff_iff {x : KummerCoeff K n} :
    x ∈ H0 (AbsoluteGaloisGroup K) (KummerCoeff K n) ↔
      ∃ a : rootsOfUnity n K,
        restrictRootsOfUnity (algebraMap K (SeparableClosure K)) n a = x.toMul := by
  constructor
  · intro hx
    have hu : kummerCoeffIncl K n x ∈ H0 (AbsoluteGaloisGroup K) (UnitsCoeff K) := by
      rw [FixedPoints.mem_addSubgroup] at hx ⊢
      intro σ
      rw [← kummerCoeffIncl_equivariant, hx σ]
    obtain ⟨a, ha⟩ := mem_H0_unitsCoeff_iff.mp hu
    rw [toMul_kummerCoeffIncl] at ha
    have hpow : a ^ n = 1 := Units.map_injective (algebraMap K (SeparableClosure K)).injective
      (by rw [map_pow, map_one, ha]; exact (mem_rootsOfUnity n _).mp x.toMul.property)
    exact ⟨⟨a, (mem_rootsOfUnity n a).mpr hpow⟩, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩
    rw [FixedPoints.mem_addSubgroup]
    intro σ
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, ← ha]
    exact Units.ext (by simp)

variable (K)

/-- The roots of unity of `K` are canonically the Galois invariants of those of `Kˢ`. -/
def baseRootsOfUnityEquivInvariants :
    Additive (rootsOfUnity n K) ≃+ H0 (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
  AddEquiv.ofBijective
    ((MonoidHom.toAdditive (restrictRootsOfUnity (algebraMap K (SeparableClosure K)) n)).codRestrict
      _ fun a ↦ (mem_H0_kummerCoeff_iff n).mpr ⟨a.toMul, rfl⟩)
    ⟨fun a b h ↦ Additive.toMul.injective <|
        restrictRootsOfUnity_injective _ n (algebraMap K (SeparableClosure K)).injective
          (congrArg (fun x : H0 (AbsoluteGaloisGroup K) (KummerCoeff K n) ↦
            (x : KummerCoeff K n).toMul) h),
      fun x ↦ by
        obtain ⟨a, ha⟩ := (mem_H0_kummerCoeff_iff n).mp x.property
        exact ⟨Additive.ofMul a, Subtype.ext (Additive.toMul.injective ha)⟩⟩

/-- The invariant associated to a base-field root of unity is its usual image in `Kˢ`. -/
@[simp]
theorem coe_baseRootsOfUnityEquivInvariants (a : Additive (rootsOfUnity n K)) :
    (baseRootsOfUnityEquivInvariants K n a : KummerCoeff K n) =
      Additive.ofMul (restrictRootsOfUnity (algebraMap K (SeparableClosure K)) n a.toMul) :=
  (rfl)

section Embedded

variable (L : Type*) [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)

/-- **A unit of `L` as an invariant of `(Kˢ)ˣ` under `Gal(Kˢ/σ(L))`**: every automorphism of `Kˢ`
fixing `σ(L)` fixes `σ b`. For the subgroup cut out by `σ` this is what
`TauCeti.baseUnitsEquivInvariants` is for the whole of `G_K`. -/
def embeddedUnitsInvariants (b : Lˣ) : H0 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K) :=
  ⟨Additive.ofMul (Units.map σ.toRingHom.toMonoidHom b), by
    refine (FixedPoints.mem_addSubgroup _ _ _).2 fun h => ?_
    rw [Subgroup.smul_def (α := UnitsCoeff K), ← Additive.ofMul_smul]
    exact congrArg Additive.ofMul (Units.ext
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h.property (σ b) ⟨b, rfl⟩))⟩

/-- The invariant attached to a unit of `L` is the image of that unit in `(Kˢ)ˣ`. -/
@[simp]
theorem toMul_coe_embeddedUnitsInvariants (b : Lˣ) :
    ((embeddedUnitsInvariants K L σ b : UnitsCoeff K).toMul : (SeparableClosure K)ˣ) =
      Units.map σ.toRingHom.toMonoidHom b :=
  (rfl)

/-- The unit `1` of `L` is the zero invariant. -/
@[simp]
theorem embeddedUnitsInvariants_one : embeddedUnitsInvariants K L σ 1 = 0 :=
  Subtype.ext <| Additive.toMul.injective <| map_one (Units.map σ.toRingHom.toMonoidHom)

/-- Multiplication of units of `L` becomes addition of invariants. -/
@[simp]
theorem embeddedUnitsInvariants_mul (a b : Lˣ) :
    embeddedUnitsInvariants K L σ (a * b) =
      embeddedUnitsInvariants K L σ a + embeddedUnitsInvariants K L σ b :=
  Subtype.ext <| Additive.toMul.injective <| map_mul (Units.map σ.toRingHom.toMonoidHom) a b

/-- **On a unit of `K`, the invariant attached through `σ` is the base invariant**: `σ` is a
`K`-embedding, so the image of `a ∈ Kˣ` in `Lˣ` gives the invariant that
`TauCeti.baseUnitsEquivInvariants` attaches to `a`, read in `(Kˢ)ˣ`. -/
@[simp]
theorem coe_embeddedUnitsInvariants_map_algebraMap (a : Kˣ) :
    (embeddedUnitsInvariants K L σ (Units.map (algebraMap K L : K →* L) a) : UnitsCoeff K) =
      baseUnitsEquivInvariants K (Additive.ofMul a) :=
  Additive.toMul.injective <| Units.ext <| by simp

variable {K L σ} in
/-- **A unit of `Kˢ` fixed by `Gal(Kˢ/σ(L))` comes from `Lˣ`.** This is the fixed-field theorem
`InfiniteGalois.fixedField_fixingSubgroup` for the intermediate field `σ(L)`, read on units. -/
theorem mem_H0_fixingSubgroup_unitsCoeff_iff {u : UnitsCoeff K} :
    u ∈ H0 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K) ↔
      ∃ b : Lˣ, Units.map σ.toRingHom.toMonoidHom b = u.toMul := by
  refine ⟨fun hu => ?_, ?_⟩
  · have hfix : ((u.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ∈
        IntermediateField.fixedField σ.fieldRange.fixingSubgroup :=
      (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => by
        have h := (FixedPoints.mem_addSubgroup _ _ _).1 hu ⟨g, hg⟩
        rw [Subgroup.smul_def (α := UnitsCoeff K)] at h
        have h' := congrArg (fun v : UnitsCoeff K =>
          ((v.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) h
        simp only [Additive.toMul_smul] at h'
        simpa [AlgEquiv.smul_units_def] using h'
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hfix
    obtain ⟨b, hb⟩ := hfix
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact u.toMul.ne_zero (by simpa using hb.symm)
    exact ⟨Units.mk0 b hb0, Units.ext hb⟩
  · rintro ⟨b, hb⟩
    have hu : u = embeddedUnitsInvariants K L σ b :=
      Additive.toMul.injective (hb.symm.trans (toMul_coe_embeddedUnitsInvariants K L σ b).symm)
    rw [hu]
    exact (embeddedUnitsInvariants K L σ b).property

/-- **The invariants of `(Kˢ)ˣ` under `Gal(Kˢ/σ(L))` are the units of `L`**, that is
`H⁰(Gal(Kˢ/σ(L)), (Kˢ)ˣ) ≅ Lˣ`: the additive equivalence whose forward map is
`embeddedUnitsInvariants`. For `σ(L) = K` this is `TauCeti.baseUnitsEquivInvariants`. -/
def embeddedUnitsEquivInvariants :
    Additive Lˣ ≃+ H0 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K) :=
  AddEquiv.ofBijective
    ({ toFun := fun b => embeddedUnitsInvariants K L σ b.toMul
       map_zero' := embeddedUnitsInvariants_one K L σ
       map_add' := fun a b => embeddedUnitsInvariants_mul K L σ a.toMul b.toMul } :
      Additive Lˣ →+ H0 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K))
    ⟨fun a b h => Additive.toMul.injective <| Units.map_injective σ.toRingHom.injective <| by
        simpa using congrArg (fun v : H0 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K) =>
          ((v : UnitsCoeff K).toMul : (SeparableClosure K)ˣ)) h,
      fun u => by
        obtain ⟨b, hb⟩ := mem_H0_fixingSubgroup_unitsCoeff_iff.1 u.property
        exact ⟨Additive.ofMul b, Subtype.ext (Additive.toMul.injective
          ((toMul_coe_embeddedUnitsInvariants K L σ b).trans hb))⟩⟩

/-- `embeddedUnitsEquivInvariants` sends a unit of `L` to its invariant `embeddedUnitsInvariants`.
-/
@[simp]
theorem embeddedUnitsEquivInvariants_apply (b : Additive Lˣ) :
    embeddedUnitsEquivInvariants K L σ b = embeddedUnitsInvariants K L σ b.toMul :=
  (rfl)

/-- **`embeddedUnitsInvariants` is Galois-equivariant**, in `simp`-normal form: for normal `L/K`,
embedding by `σ` turns the restriction `σ.restrictNormalHom g` acting on `Lˣ` into the action of
`g` on `(Kˢ)ˣ`. -/
@[simp]
theorem coe_embeddedUnitsInvariants_map_restrictNormalHom [Normal K L]
    (g : AbsoluteGaloisGroup K) (b : Lˣ) :
    (embeddedUnitsInvariants K L σ (Units.map (σ.restrictNormalHom g : L →* L) b) :
        UnitsCoeff K) =
      g • (embeddedUnitsInvariants K L σ b : UnitsCoeff K) := by
  refine Additive.toMul.injective (Units.ext ?_)
  rw [Additive.toMul_smul, toMul_coe_embeddedUnitsInvariants, toMul_coe_embeddedUnitsInvariants,
    AlgEquiv.smul_units_def]
  simp only [Units.coe_map]
  exact σ.restrictNormalHom_commutes g b

/-- **`embeddedUnitsEquivInvariants` is Galois-equivariant**: for normal `L/K`, embedding by `σ`
turns the action of the restriction `σ.restrictNormalHom g` on `Lˣ` into the action of `g` on
`(Kˢ)ˣ`. -/
theorem embeddedUnitsEquivInvariants_restrictNormalHom_smul [Normal K L]
    (g : AbsoluteGaloisGroup K) (b : Additive Lˣ) :
    (embeddedUnitsEquivInvariants K L σ (Additive.ofMul (σ.restrictNormalHom g • b.toMul)) :
        UnitsCoeff K) =
      g • (embeddedUnitsEquivInvariants K L σ b : UnitsCoeff K) := by
  simp

end Embedded

/-! ### The trivialization of `μₙ` by a primitive `n`-th root of unity -/

section Trivialization

variable {K n} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- The trivialization `ℤ/n ≃ μₙ`, `i ↦ ζ ^ i`, of a primitive `n`-th root of unity `ζ ∈ K`. -/
def _root_.IsPrimitiveRoot.kummerCoeffTrivialization : ZMod n ≃ₗ[ZMod n] KummerCoeff K n :=
  ((hζ.isUnit_unit (NeZero.ne n)).map_of_injective (Units.map_injective
    (algebraMap K (SeparableClosure K)).injective)).zmodEquivRootsOfUnity.toLinearEquiv
      (ZMod.map_smul _)

/-- The trivialization of `μₙ` attached to `ζ` sends the class of an integer `k` to `ζ ^ k`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.coe_toMul_kummerCoeffTrivialization_intCast (k : ℤ) :
    (((hζ.kummerCoeffTrivialization (k : ZMod n)).toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K) = algebraMap K (SeparableClosure K) ζ ^ k := by
  rw [IsPrimitiveRoot.kummerCoeffTrivialization, AddEquiv.coe_toLinearEquiv,
    IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_intCast]
  simp

/-- The trivialization of `μₙ` attached to `ζ` sends the class of a natural number `k` to
`ζ ^ k`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.coe_toMul_kummerCoeffTrivialization_natCast (k : ℕ) :
    (((hζ.kummerCoeffTrivialization (k : ZMod n)).toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K) = algebraMap K (SeparableClosure K) ζ ^ k := by
  simpa using hζ.coe_toMul_kummerCoeffTrivialization_intCast k

/-- The trivialization of `μₙ` attached to `ζ` sends `1` to `ζ`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.coe_toMul_kummerCoeffTrivialization_one :
    (((hζ.kummerCoeffTrivialization 1).toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      algebraMap K (SeparableClosure K) ζ := by
  simpa using hζ.coe_toMul_kummerCoeffTrivialization_natCast 1

/-- The inverse of the trivialization of `μₙ` attached to `ζ` sends `ζ ^ k` to the class of `k`. -/
theorem _root_.IsPrimitiveRoot.kummerCoeffTrivialization_symm_apply_of_eq_zpow {x : KummerCoeff K n}
    {k : ℤ} (hx : ((x.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      algebraMap K (SeparableClosure K) ζ ^ k) :
    hζ.kummerCoeffTrivialization.symm x = k := by
  rw [LinearEquiv.symm_apply_eq]
  exact KummerCoeff.ext (hx.trans (hζ.coe_toMul_kummerCoeffTrivialization_intCast k).symm)

include hζ in
/-- A primitive `n`-th root of unity `ζ ∈ K` generates `μₙ`: every element is a multiple of the
element `g` with value `ζ`. -/
theorem _root_.IsPrimitiveRoot.mem_zmultiples_kummerCoeff {g : KummerCoeff K n}
    (hg : ((g.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) =
      algebraMap K (SeparableClosure K) ζ) (x : KummerCoeff K n) :
    x ∈ AddSubgroup.zmultiples g := by
  have h : IsPrimitiveRoot (g.toMul : (SeparableClosure K)ˣ) n := IsPrimitiveRoot.coe_units_iff.1
    (hg ▸ hζ.map_of_injective (algebraMap K (SeparableClosure K)).injective)
  exact h.mem_zmultiples_ofMul_of_isCyclic x

/-- For a unit `u` of `ℤ/n` represented by `k`, the trivialization of `μₙ` attached to `ζ ^ k` is
`u` times the one attached to `ζ`. -/
theorem _root_.IsPrimitiveRoot.kummerCoeffTrivialization_pow {k : ℕ}
    (hζk : IsPrimitiveRoot (ζ ^ k) n) {u : (ZMod n)ˣ} (hu : (k : ZMod n) = u) :
    hζk.kummerCoeffTrivialization = u • hζ.kummerCoeffTrivialization := by
  ext1 x
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  have h : (k : ZMod n) • hζ.kummerCoeffTrivialization (m : ZMod n) =
      hζ.kummerCoeffTrivialization ((k * m : ℤ) : ZMod n) := by
    rw [← map_smul, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [LinearEquiv.smul_apply, ← hu, h]
  refine KummerCoeff.ext ?_
  rw [hζk.coe_toMul_kummerCoeffTrivialization_intCast,
    hζ.coe_toMul_kummerCoeffTrivialization_intCast, map_pow, zpow_mul, zpow_natCast]

end Trivialization

/-! ### Trivial coefficients `ℤ/n` and a primitive `n`-th root of unity -/

section PrimitiveRoot

variable {K n} [NeZero n] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n)
  [DistribMulAction (AbsoluteGaloisGroup K) (ZMod n)]
  (hZ : ∀ (g : AbsoluteGaloisGroup K) (x : ZMod n), g • x = x)

/-- The equivariant isomorphism `ℤ/n → μₙ`, `k ↦ ζ ^ k`, for a primitive `n`-th root of unity `ζ`
of `K` and the trivial action on `ℤ/n`, as an equivariant homomorphism: the trivialization
`IsPrimitiveRoot.kummerCoeffTrivialization` of `μₙ` by `ζ`. It is bijective by
`IsPrimitiveRoot.zmodToKummerCoeff_bijective`. -/
def _root_.IsPrimitiveRoot.zmodToKummerCoeff : ZMod n →+[AbsoluteGaloisGroup K] KummerCoeff K n :=
  { (IsPrimitiveRoot.coe_units_iff.2 hζ).kummerCoeffTrivialization.toAddMonoidHom with
    map_smul' := fun g x ↦ by
      rw [hZ]
      exact (smul_kummerCoeff_eq_self (IsPrimitiveRoot.coe_units_iff.2 hζ) g _).symm }

/-- The equivariant map `ℤ/n → μₙ` is the trivialization of `μₙ` attached to `ζ`. -/
-- Not `@[simp]`: the normal form is the power of `ζ` in `coe_toMul_zmodToKummerCoeff_intCast`.
theorem _root_.IsPrimitiveRoot.zmodToKummerCoeff_apply (x : ZMod n) :
    hζ.zmodToKummerCoeff hZ x =
      (IsPrimitiveRoot.coe_units_iff.2 hζ).kummerCoeffTrivialization x :=
  (rfl)

/-- The map `ℤ/n → μₙ` sends the class of an integer `k` to `ζ ^ k`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.coe_toMul_zmodToKummerCoeff_intCast (k : ℤ) :
    ((hζ.zmodToKummerCoeff hZ (k : ZMod n)).toMul : (SeparableClosure K)ˣ) =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom ζ ^ k := by
  ext
  rw [hζ.zmodToKummerCoeff_apply hZ,
    IsPrimitiveRoot.coe_toMul_kummerCoeffTrivialization_intCast]
  simp

/-- The map `ℤ/n → μₙ`, `k ↦ ζ ^ k`, is bijective. -/
theorem _root_.IsPrimitiveRoot.zmodToKummerCoeff_bijective :
    Function.Bijective (hζ.zmodToKummerCoeff hZ) := by
  rw [funext (hζ.zmodToKummerCoeff_apply hZ)]
  exact LinearEquiv.bijective _

/-- The equivariant map `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k`, for a primitive `n`-th root of unity `ζ` of
`K` and the trivial action on `ℤ/n`. -/
def _root_.IsPrimitiveRoot.zmodCoeffToUnits : ZMod n →+[AbsoluteGaloisGroup K] UnitsCoeff K :=
  (kummerCoeffInclHom K n).comp (hζ.zmodToKummerCoeff hZ)

/-- The map `ℤ/n → (Kˢ)ˣ` is the composite of `ℤ/n → μₙ` and the inclusion `μₙ ↪ (Kˢ)ˣ`, as an
equivariant homomorphism. -/
theorem _root_.IsPrimitiveRoot.zmodCoeffToUnits_eq_comp :
    hζ.zmodCoeffToUnits hZ = (kummerCoeffInclHom K n).comp (hζ.zmodToKummerCoeff hZ) :=
  (rfl)

/-- The value of `ℤ/n → (Kˢ)ˣ` at `x` is the value of `ℤ/n → μₙ` at `x`, read in `(Kˢ)ˣ`. -/
-- Not `@[simp]`: the normal form is the power of `ζ` in `toMul_zmodCoeffToUnits_intCast`.
theorem _root_.IsPrimitiveRoot.zmodCoeffToUnits_apply (x : ZMod n) :
    hζ.zmodCoeffToUnits hZ x = kummerCoeffIncl K n (hζ.zmodToKummerCoeff hZ x) := by
  rw [hζ.zmodCoeffToUnits_eq_comp hZ, DistribMulActionHom.comp_apply, kummerCoeffInclHom_apply]

/-- The map `ℤ/n → (Kˢ)ˣ` sends the class of an integer `k` to `ζ ^ k`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.toMul_zmodCoeffToUnits_intCast (k : ℤ) :
    (hζ.zmodCoeffToUnits hZ (k : ZMod n)).toMul =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom ζ ^ k :=
  (congrArg Additive.toMul (hζ.zmodCoeffToUnits_apply hZ k)).trans
    ((toMul_kummerCoeffIncl K n _).trans (hζ.coe_toMul_zmodToKummerCoeff_intCast hZ k))

/-- The map `ℤ/n → (Kˢ)ˣ` sends `1` to `ζ`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.toMul_zmodCoeffToUnits_one :
    (hζ.zmodCoeffToUnits hZ 1).toMul =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom ζ := by
  have h := hζ.toMul_zmodCoeffToUnits_intCast hZ 1
  rwa [Int.cast_one, zpow_one] at h

/-- The map `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k`, is injective. -/
theorem _root_.IsPrimitiveRoot.zmodCoeffToUnits_injective :
    Function.Injective (hζ.zmodCoeffToUnits hZ) :=
  fun _ _ h ↦ (hζ.zmodToKummerCoeff_bijective hZ).injective <| kummerCoeffIncl_injective K n <|
    (hζ.zmodCoeffToUnits_apply hZ _).symm.trans (h.trans (hζ.zmodCoeffToUnits_apply hZ _))

end PrimitiveRoot

end TauCeti
