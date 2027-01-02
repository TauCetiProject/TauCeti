/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Group.Prod
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom

/-!
# The group of `n`th power classes `G ⧸ Gⁿ`

For a commutative group `G` the subgroup `Gⁿ` of `n`th powers is the range of `powMonoidHom n`,
and this file names it together with the quotient `G ⧸ Gⁿ` and the class of an element. At `n = 2`
the subgroup is Mathlib's `Subgroup.square G`, by `TauCeti.square_eq_range_powMonoidHom`.

## Main definitions

* `TauCeti.powerSubgroup`: the subgroup `Gⁿ ≤ G`, whose elements are characterised as the `n`th
  powers by `TauCeti.mem_powerSubgroup_iff`, and which is the range of `powMonoidHom n` by
  `TauCeti.powerSubgroup_eq_range_powMonoidHom`.
* `TauCeti.powerClassQuotient`, `TauCeti.powerClassHom`: the quotient `G ⧸ Gⁿ` and the map taking
  an element to its power class. It is surjective (`TauCeti.powerClassHom_surjective`) with kernel
  `Gⁿ` (`TauCeti.ker_powerClassHom`), so it presents `G ⧸ Gⁿ` as the quotient of `G` by the `n`th
  powers. For `n = 1` the quotient is trivial.
* `Units.powerClassHom_eq_one_iff_exists_pow` tests triviality of a unit's power class by taking
  roots in the underlying monoid, and `Units.powerClassHom_eq_of_mul_pow_eq` compares the power
  classes of two units of a commutative group with zero that agree up to `k`th powers.
* `Subgroup.powerSubgroup_index_le`: a subgroup of index `m` contains `Gᵐ`.
* `TauCeti.powerClassLift`: the map `G ⧸ Gⁿ → M` induced by a homomorphism `G →* M` that kills
  `n`th powers.
* `Function.MulExact.powerClassLift_shortExact`: an exact sequence `A → A → C → B → B` with
  outer maps given by `n`th powers yields `1 → A/Aⁿ → C → B[n] → 1`, where `B[n]` is the kernel
  of the `n`th power map on `B`.
* `TauCeti.powerClassMap`: the map `G ⧸ Gⁿ → H ⧸ Hⁿ` induced by a homomorphism `G →* H`, which
  carries `n`th powers to `n`th powers. The class of `g` lies in its kernel exactly when `f g`
  is an `n`th power (`TauCeti.powerClassHom_mem_ker_powerClassMap_iff`). It is functorial
  (`TauCeti.powerClassMap_id`, `TauCeti.powerClassMap_comp`); for a field extension `L/K` and
  `f` the map `Kˣ →* Lˣ` it is the map of power classes along which Kummer theory is natural in
  the field. In a tower `L → K → E`,
  power classes of `Kˣ` coming from `Lˣ` map to power classes of `Eˣ` coming from `Lˣ`
  (`TauCeti.powerClassMap_algebraMap_mem_range`).
* `TauCeti.powerClassCongr`, `TauCeti.powerClassProdMulEquiv`: an isomorphism `G ≃* H` induces an
  isomorphism of power classes, and the power classes of `G × H` are the pairs of power classes.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G] (n : ℕ)

/-- **The subgroup of `n`th powers** `Gⁿ ≤ G`. -/
def powerSubgroup : Subgroup G :=
  (powMonoidHom n : G →* G).range

/-- The subgroup `Gⁿ` is the range of the `n`th power homomorphism. -/
theorem powerSubgroup_eq_range_powMonoidHom :
    powerSubgroup G n = (powMonoidHom n : G →* G).range :=
  (rfl)

/-- **The group of `n`th power classes** `G ⧸ Gⁿ`. -/
abbrev powerClassQuotient : Type _ :=
  G ⧸ powerSubgroup G n

/-- The quotient homomorphism `G → G ⧸ Gⁿ`. -/
def powerClassHom : G →* powerClassQuotient G n :=
  QuotientGroup.mk' (powerSubgroup G n)

/-- The kernel of the power-class homomorphism is the subgroup `Gⁿ` of `n`th powers. -/
@[simp]
theorem ker_powerClassHom : (powerClassHom G n).ker = powerSubgroup G n :=
  QuotientGroup.ker_mk' (powerSubgroup G n)

/-- Every power class is the class of an element: `powerClassHom` is surjective. -/
theorem powerClassHom_surjective : Function.Surjective (powerClassHom G n) :=
  QuotientGroup.mk'_surjective (powerSubgroup G n)

variable {G}

/-- The power-class homomorphism sends `g` to its quotient class. -/
@[simp]
theorem powerClassHom_apply (g : G) : powerClassHom G n g = QuotientGroup.mk g := by
  exact QuotientGroup.mk'_apply (powerSubgroup G n) g

/-- An element belongs to `Gⁿ` exactly when it is an `n`th power. -/
@[simp]
theorem mem_powerSubgroup_iff {g : G} : g ∈ powerSubgroup G n ↔ ∃ h : G, h ^ n = g := by
  rw [powerSubgroup, MonoidHom.mem_range]
  exact exists_congr fun h => by rw [powMonoidHom_apply]

/-- A unit has trivial power class exactly when its value has a `k`th root in the
underlying monoid. This includes `k = 0`, when both sides say that the unit is one. -/
theorem _root_.Units.powerClassHom_eq_one_iff_exists_pow {M : Type*} [CommMonoid M] {k : ℕ}
    (u : Mˣ) :
    powerClassHom Mˣ k u = 1 ↔ ∃ z : M, z ^ k = u := by
  rw [← MonoidHom.mem_ker, ker_powerClassHom, powerSubgroup_eq_range_powMonoidHom,
    ← QuotientGroup.eq_one_iff, powMonoidHom_range_mk_eq_one_iff_exists_pow]

/-- In a commutative group with zero, two units `u` and `v` with `u * c ^ k = v * d ^ k` for some
`d ≠ 0` have the same `k`th power class. -/
theorem _root_.Units.powerClassHom_eq_of_mul_pow_eq {M : Type*} [CommGroupWithZero M] {k : ℕ}
    {u v : Mˣ} {c d : M} (hd : d ≠ 0) (h : u * c ^ k = v * d ^ k) :
    powerClassHom Mˣ k u = powerClassHom Mˣ k v := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, pow_zero, mul_one, mul_one] at h
    rw [Units.ext h]
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hk, mul_zero, eq_comm] at h
    exact mul_ne_zero v.ne_zero (pow_ne_zero k hd) h
  rw [← div_eq_one, ← map_div, Units.powerClassHom_eq_one_iff_exists_pow]
  refine ⟨d / c, ?_⟩
  rw [Units.val_div_eq_div_val, div_pow, div_eq_div_iff (pow_ne_zero k hc) v.ne_zero, mul_comm, h,
    mul_comm]

/-- **`n` kills the power classes**: every element of `G ⧸ Gⁿ` has `n`th power `1`. -/
@[simp]
theorem powerClassQuotient_pow_eq_one (x : powerClassQuotient G n) : x ^ n = 1 :=
  QuotientGroup.pow_eq_one_quotient_range_powMonoidHom n x

/-- For exponent one, every element represents the same power class. -/
instance instSubsingletonPowerClassQuotientOne : Subsingleton (powerClassQuotient G 1) :=
  subsingleton_of_forall_eq 1 fun x ↦ by
    simpa only [pow_one] using powerClassQuotient_pow_eq_one 1 x

/-- **A subgroup contains the powers to the exponent of its index**: `(G ⧸ H)` has order
`[G : H]`, so `g ^ [G : H] ∈ H` for every `g`. When `H` has infinite index the exponent is `0`
and the statement is trivial. -/
theorem _root_.Subgroup.powerSubgroup_index_le (H : Subgroup G) :
    powerSubgroup G H.index ≤ H := fun _ hx ↦ by
  obtain ⟨g, rfl⟩ := (mem_powerSubgroup_iff _).1 hx
  exact H.pow_index_mem g

/-! ### The universal property -/

section Lift

variable {n}

/-- A homomorphism that kills `n`th powers descends to the group of `n`th power classes. -/
def powerClassLift {M : Type*} [Monoid M] (f : G →* M) (h : ∀ x, f (x ^ n) = 1) :
    powerClassQuotient G n →* M :=
  QuotientGroup.lift (powerSubgroup G n) f fun _ hx ↦ by
    obtain ⟨x, rfl⟩ := (mem_powerSubgroup_iff n).1 hx
    exact h x

/-- On the class of `x` the descended homomorphism has the value at `x`. -/
@[simp]
theorem powerClassLift_mk {M : Type*} [Monoid M] {f : G →* M} (h : ∀ x, f (x ^ n) = 1) (x : G) :
    powerClassLift f h (QuotientGroup.mk x) = f x := by
  rw [powerClassLift, QuotientGroup.lift_mk']

/-- The descended homomorphism factors the original one through the power classes. -/
@[simp]
theorem powerClassLift_comp_powerClassHom {M : Type*} [Monoid M] {f : G →* M}
    (h : ∀ x, f (x ^ n) = 1) : (powerClassLift f h).comp (powerClassHom G n) = f := by
  rw [powerClassLift, powerClassHom, QuotientGroup.lift_comp_mk']

/-- The descended homomorphism is injective exactly when only `n`th powers are killed. -/
theorem powerClassLift_injective_iff {M : Type*} [Monoid M] {f : G →* M}
    (h : ∀ x, f (x ^ n) = 1) :
    Function.Injective (powerClassLift f h) ↔ f.ker = powerSubgroup G n := by
  rw [powerClassLift, QuotientGroup.injective_lift_iff, eq_comm]

/-- Descending to power classes does not change the range. -/
@[simp]
theorem range_powerClassLift {M : Type*} [Group M] {f : G →* M} (h : ∀ x, f (x ^ n) = 1) :
    (powerClassLift f h).range = f.range := by
  rw [← MonoidHom.range_comp_of_surjective _ _ (powerClassHom_surjective G n),
    powerClassLift_comp_powerClassHom]

end Lift

/-! ### Functoriality -/

variable {H : Type*} [CommGroup H]

/-- A homomorphism carries `n`th powers to `n`th powers: `Gⁿ` lies in the preimage of `Hⁿ`. -/
theorem powerSubgroup_le_comap (f : G →* H) :
    powerSubgroup G n ≤ (powerSubgroup H n).comap f := by
  rintro _ ⟨g, rfl⟩
  exact ⟨f g, (map_pow f g n).symm⟩

/-- When `Gⁿ` (as the range of `powMonoidHom n`) has finite index in `G`, `powerSubgroup G n` has
finite index in `G`, so the quotient `powerClassQuotient G n` is finite. -/
instance instFiniteIndexPowerSubgroup {G : Type*} [CommGroup G] {n : ℕ}
    [(powMonoidHom n : G →* G).range.FiniteIndex] :
    (powerSubgroup G n).FiniteIndex :=
  powerSubgroup_eq_range_powMonoidHom G n ▸ inferInstance

/-- When `Gⁿ` has finite index in `G`, it has finite relative index in every subgroup `Δ` of `G`
(equivalently, `Δ` has finite index over `Δ ∩ Gⁿ`). -/
instance instIsFiniteRelIndexRangePowMonoidHom {G : Type*} [CommGroup G] {n : ℕ}
    [(powMonoidHom n : G →* G).range.FiniteIndex] (Δ : Subgroup G) :
    (powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ :=
  Subgroup.isFiniteRelIndex_of_finiteIndex

/-- A subgroup `Δ` of `G` meeting `Gⁿ` in a subgroup of finite index also meets the preimage of
`Hⁿ` under a homomorphism `f : G →* H` in a subgroup of finite index. -/
instance _root_.MonoidHom.isFiniteRelIndex_comap_range_powMonoidHom {G H : Type*} [CommGroup G]
    [CommGroup H] (f : G →* H) (n : ℕ) (Δ : Subgroup G)
    [(powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ] :
    ((powMonoidHom n : H →* H).range.comap f).IsFiniteRelIndex Δ := by
  let : (powerSubgroup G n).IsFiniteRelIndex Δ := by
    simpa only [powerSubgroup] using
      (inferInstance : (powMonoidHom n : G →* G).range.IsFiniteRelIndex Δ)
  exact Subgroup.isFiniteRelIndex_of_le_left Δ (powerSubgroup_le_comap n f)

/-- **The map of power classes** `G ⧸ Gⁿ → H ⧸ Hⁿ` induced by a homomorphism `f : G →* H`, the
class of `g` going to the class of `f g`. -/
def powerClassMap (f : G →* H) : powerClassQuotient G n →* powerClassQuotient H n :=
  QuotientGroup.map (powerSubgroup G n) (powerSubgroup H n) f (powerSubgroup_le_comap n f)

/-- `powerClassMap` sends the class of `g` to the class of `f g`. -/
@[simp]
theorem powerClassMap_mk (f : G →* H) (g : G) :
    powerClassMap n f (QuotientGroup.mk g) = QuotientGroup.mk (f g) :=
  QuotientGroup.map_mk _ _ _ _ g

/-- `powerClassMap` is the map of power classes compatible with `powerClassHom`:
`powerClassMap n f ∘ powerClassHom G n = powerClassHom H n ∘ f`. -/
theorem powerClassMap_comp_powerClassHom (f : G →* H) :
    (powerClassMap n f).comp (powerClassHom G n) = (powerClassHom H n).comp f := by
  ext g
  simp

/-- The class of `g` lies in the kernel of `powerClassMap n f` exactly when `f g` is an `n`th
power. -/
theorem powerClassHom_mem_ker_powerClassMap_iff (f : G →* H) {g : G} :
    powerClassHom G n g ∈ (powerClassMap n f).ker ↔ f g ∈ powerSubgroup H n := by
  rw [MonoidHom.mem_ker, powerClassHom_apply, powerClassMap_mk, QuotientGroup.eq_one_iff]

/-- The identity induces the identity on power classes. -/
@[simp]
theorem powerClassMap_id : powerClassMap n (MonoidHom.id G) = MonoidHom.id _ := by
  ext g
  simp

/-- The map of power classes of a composite is the composite of the maps of power classes. -/
theorem powerClassMap_comp {P : Type*} [CommGroup P] (f : G →* H) (f' : H →* P) :
    powerClassMap n (f'.comp f) = (powerClassMap n f').comp (powerClassMap n f) := by
  ext g
  simp

/-- An isomorphism carries `n`th powers onto `n`th powers: the image of `Gⁿ` is `Hⁿ`. -/
theorem map_powerSubgroup (e : G ≃* H) :
    (powerSubgroup G n).map (e : G →* H) = powerSubgroup H n := by
  simpa only [powerSubgroup_eq_range_powMonoidHom] using e.map_range_powMonoidHom n

/-- **The isomorphism of power classes** `G ⧸ Gⁿ ≃* H ⧸ Hⁿ` induced by an isomorphism `e : G ≃* H`,
the class of `g` going to the class of `e g`. -/
def powerClassCongr (e : G ≃* H) : powerClassQuotient G n ≃* powerClassQuotient H n :=
  QuotientGroup.congr _ _ e (map_powerSubgroup n e)

/-- `powerClassCongr` sends the class of `g` to the class of `e g`. -/
@[simp]
theorem powerClassCongr_mk (e : G ≃* H) (g : G) :
    powerClassCongr n e (QuotientGroup.mk g) = QuotientGroup.mk (e g) :=
  QuotientGroup.congr_mk _ _ _ _ g

/-- The `n`th powers of a product are the products of `n`th powers: `(G × H)ⁿ = Gⁿ × Hⁿ`. -/
theorem powerSubgroup_prod :
    powerSubgroup (G × H) n = (powerSubgroup G n).prod (powerSubgroup H n) := by
  simpa only [powerSubgroup_eq_range_powMonoidHom] using Subgroup.range_powMonoidHom_prod n

/-- **The power classes of a product** are the pairs of power classes:
`(G × H) ⧸ (G × H)ⁿ ≃* G ⧸ Gⁿ × H ⧸ Hⁿ`. -/
def powerClassProdMulEquiv :
    powerClassQuotient (G × H) n ≃* powerClassQuotient G n × powerClassQuotient H n :=
  (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_prod n)).trans (QuotientGroup.prodMulEquiv _ _)

/-- `powerClassProdMulEquiv` sends the class of `(g, h)` to the pair of the classes of `g` and
`h`. -/
@[simp]
theorem powerClassProdMulEquiv_mk (x : G × H) :
    powerClassProdMulEquiv n (QuotientGroup.mk x) =
      (QuotientGroup.mk x.1, QuotientGroup.mk x.2) := by
  rw [powerClassProdMulEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.prodMulEquiv_apply]
  exact Quotient.liftOn'_mk'' _ _ x

/-- A power class of `H` coming from `G` maps to a power class of `P` coming from `G`. -/
theorem powerClassMap_mem_range_comp {P : Type*} [CommGroup P] {f : G →* H} (f' : H →* P)
    {x : powerClassQuotient H n} (hx : x ∈ (powerClassMap n f).range) :
    powerClassMap n f' x ∈ (powerClassMap n (f'.comp f)).range := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, by rw [powerClassMap_comp, MonoidHom.comp_apply]⟩

/-- In a tower `L → K → E`, if a power class of `Kˣ` is the class of a unit of `L`, so is its image
among the power classes of `Eˣ`. -/
theorem powerClassMap_algebraMap_mem_range {L K E : Type*} [CommSemiring L] [CommSemiring K]
    [CommSemiring E] [Algebra L K] [Algebra K E] [Algebra L E] [IsScalarTower L K E] {n : ℕ}
    {x : powerClassQuotient Kˣ n}
    (hx : x ∈ (powerClassMap n (Units.map (algebraMap L K : L →* K))).range) :
    powerClassMap n (Units.map (algebraMap K E : K →* E)) x ∈
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).range := by
  have hL : (Units.map (algebraMap K E : K →* E)).comp (Units.map (algebraMap L K : L →* K)) =
      Units.map (algebraMap L E : L →* E) :=
    MonoidHom.ext fun a ↦ Units.ext <| by simp [← IsScalarTower.algebraMap_apply L K E]
  exact hL ▸ powerClassMap_mem_range_comp n _ hx

end TauCeti

namespace Function.MulExact

open TauCeti

variable {A B C : Type*} [CommGroup A] [CommGroup B] [Group C] {n : ℕ} {δ : A →* C} {p : C →* B}

/-- If the `n`th powers are the kernel of `δ`, then `δ` is injective on `n`th power classes. -/
theorem injective_powerClassLift (hδ : MulExact (powMonoidHom n) δ) :
    Injective (powerClassLift δ hδ.apply_apply_eq_one) := by
  refine (powerClassLift_injective_iff hδ.apply_apply_eq_one).2 ?_
  rw [powerSubgroup_eq_range_powMonoidHom, hδ.monoidHom_ker_eq]

/-- **The Kummer step.** If `A → A → C → B → B` is exact and its outer maps are `n`th powers, then
`1 → A/Aⁿ → C → B[n] → 1` is exact. -/
theorem powerClassLift_shortExact (hδ : MulExact (powMonoidHom n) δ)
    (hδp : MulExact δ p) (hp : MulExact p (powMonoidHom n)) :
    Injective (powerClassLift δ hδ.apply_apply_eq_one) ∧
      MulExact (powerClassLift δ hδ.apply_apply_eq_one)
        (p.codRestrict (powMonoidHom (α := B) n).ker
          fun x ↦ MonoidHom.mem_ker.2 (hp.apply_apply_eq_one x)) ∧
      Surjective (p.codRestrict (powMonoidHom (α := B) n).ker
        fun x ↦ MonoidHom.mem_ker.2 (hp.apply_apply_eq_one x)) :=
  -- The quotient is by the range of `powMonoidHom n`, and `powerClassLift` is `QuotientGroup.lift`.
  hδ.quotientLift_shortExact hδp hp

end Function.MulExact
