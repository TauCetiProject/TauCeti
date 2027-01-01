/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Transfer
import TauCeti.Algebra.Module.ZMod.Val

/-!
# Kummer sequences and their Tate modules

Let `G` be a topological group and `ℓ` a natural number, a prime in applications. A **Kummer
sequence** of `G` at `ℓ` is a decreasing sequence `G = H_0 ⊇ H_1 ⊇ ⋯` of open subgroups of finite
index with `G/H_ν` abelian, such that the `ℓ^ν`-torsion `H_ν^{ab}[ℓ^ν]` of the topological
abelianization of `H_ν` is cyclic of order `ℓ^ν`, and such that the continuous transfer
`H_ν^{ab} → H_{ν+1}^{ab}` restricts to an isomorphism `H_ν^{ab}[ℓ^ν] ≅ H_{ν+1}^{ab}[ℓ^ν]`. For
the absolute Galois group `G_K` of a `p`-adic field, or its metabelian quotient, the subgroups
fixing `K(μ_{ℓ^ν})` form one (Hyeon, Proposition 3.2): by local class field theory the torsion of
`G_L^{ab}` is the image of the roots of unity of `L`, and the transfer corresponds to the
inclusion `Lˣ ⊆ L'ˣ`. The point of the definition is that it uses only the topological group.

Along a Kummer sequence the groups `H_ν^{ab}[ℓ^ν]` form an inverse system, with transition maps
`x ↦ Ver⁻¹(ℓ x)`, whose limit is the **Tate module** `T_ℓ(G, (H_ν))`, a `ℤ_ℓ`-module on which `G`
acts by conjugation (`H_ν` is normal). Here it is the group of families `(x_ν)` with
`Ver(x_ν) = ℓ x_{ν+1}`. Since each level is cyclic of order `ℓ^ν`, the group `G` acts on it
through a character `G → (ℤ/ℓ^ν)ˣ` (`KummerSequence.levelCharacter`); the transfer makes these
characters compatible, and they assemble to the **character** `χ : G → ℤ_ℓˣ` of the Kummer
sequence (`KummerSequence.character`), the scalar by which `G` acts on the Tate module
(`KummerSequence.smul_eq_character_smul`). For `G_K` and the Kummer sequence above it is the
`ℓ`-adic cyclotomic character (Hyeon, Proposition 3.2).

Everything is invariant under isomorphisms by transport of structure: a topological group
isomorphism `α : G ≃ₜ* G'` carries a Kummer sequence `(H_ν)` of `G` to the Kummer sequence
`(α H_ν)` of `G'` (`KummerSequence.map`), and `χ' ∘ α = χ` (`KummerSequence.character_map`). This
is how a group-theoretic definition of the cyclotomic character is transported along isomorphisms
of Galois groups.

## Main definitions

* `TauCeti.LocalAnabelian.KummerSequence G ℓ`: Kummer sequences of `G` at `ℓ`.
* `TauCeti.LocalAnabelian.KummerSequence.TateModule`: the Tate module of a Kummer sequence, with
  its `ℤ_ℓ`-module structure and the conjugation action of `G`.
* `TauCeti.LocalAnabelian.KummerSequence.levelCharacter`: the character `G →* (ZMod (ℓ ^ ν))ˣ`
  by which `G` acts on `H_ν^{ab}[ℓ^ν]`.
* `TauCeti.LocalAnabelian.KummerSequence.character`: the character `G →* ℤ_ℓˣ`.
* `TauCeti.LocalAnabelian.KummerSequence.map`: the image of a Kummer sequence under a topological
  group isomorphism.

## Main results

* `TauCeti.LocalAnabelian.KummerSequence.toZModPow_character`: the reduction of `χ` modulo `ℓ^ν`
  is the character of the `ν`-th level.
* `TauCeti.LocalAnabelian.KummerSequence.smul_eq_character_smul`: `G` acts on the Tate module by
  the scalars `χ(g)`.
* `TauCeti.LocalAnabelian.KummerSequence.character_map`: transport of the character,
  `χ_{(α H_ν)}(α g) = χ_{(H_ν)}(g)`.

## References

* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, Proposition 3.2.
-/

public section

noncomputable section

namespace TauCeti.LocalAnabelian

open TopologicalAbelianization

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ℓ : ℕ)

/-- A **Kummer sequence** of the topological group `G` at `ℓ`: a decreasing sequence
`G = H_0 ⊇ H_1 ⊇ ⋯` of open subgroups of finite index with `G/H_ν` abelian, such that the
`ℓ^ν`-torsion `H_ν^{ab}[ℓ^ν]` of the (additively written) topological abelianization of `H_ν` is
cyclic of order `ℓ^ν`, and such that the continuous transfer `H_ν^{ab} → H_{ν+1}^{ab}` restricts
to a bijection `H_ν^{ab}[ℓ^ν] → H_{ν+1}^{ab}[ℓ^ν]`. -/
@[ext]
structure KummerSequence where
  /-- The `ν`-th subgroup `H_ν` of the sequence. -/
  subgroup : ℕ → Subgroup G
  isOpen_subgroup (ν : ℕ) : IsOpen (subgroup ν : Set G)
  finiteIndex_subgroup (ν : ℕ) : (subgroup ν).FiniteIndex
  subgroup_zero : subgroup 0 = ⊤
  subgroup_succ_le (ν : ℕ) : subgroup (ν + 1) ≤ subgroup ν
  /-- The quotient `G/H_ν` is abelian. -/
  commutator_le (ν : ℕ) : commutator G ≤ subgroup ν
  isAddCyclic_level (ν : ℕ) :
    IsAddCyclic (TateModuleLevel ℓ (Additive (TopologicalAbelianization (subgroup ν))) ν)
  card_level (ν : ℕ) :
    Nat.card (TateModuleLevel ℓ (Additive (TopologicalAbelianization (subgroup ν))) ν) = ℓ ^ ν
  /-- The transfer `H_ν^{ab} → H_{ν+1}^{ab}` restricts to a bijection of `ℓ^ν`-torsion. -/
  bijective_transfer (ν : ℕ) :
    Function.Bijective (TateModule.levelMap (p := ℓ)
      (haveI := finiteIndex_subgroup (ν + 1)
       (transferOfLE (subgroup_succ_le ν) (isOpen_subgroup (ν + 1)) :
          TopologicalAbelianization (subgroup ν) →* TopologicalAbelianization (subgroup (ν + 1))
        ).toAdditive) ν)

namespace KummerSequence

variable {G ℓ} (S : KummerSequence G ℓ)

/-- The subgroups of a Kummer sequence have finite index. -/
instance (ν : ℕ) : (S.subgroup ν).FiniteIndex :=
  S.finiteIndex_subgroup ν

/-- The subgroups of a Kummer sequence are normal, the quotients `G/H_ν` being abelian. -/
instance (ν : ℕ) : (S.subgroup ν).Normal :=
  Subgroup.Normal.of_commutator_le (G := G) (S.commutator_le ν)

/-- The `ν`-th level `H_ν^{ab}[ℓ^ν]` of a Kummer sequence: the `ℓ^ν`-torsion of the additively
written topological abelianization of `H_ν`. -/
abbrev Level (ν : ℕ) : Type _ :=
  TateModuleLevel ℓ (Additive (TopologicalAbelianization (S.subgroup ν))) ν

/-- The levels of a Kummer sequence are cyclic. -/
instance (ν : ℕ) : IsAddCyclic (S.Level ν) :=
  S.isAddCyclic_level ν

/-- The continuous transfer `H_ν^{ab} → H_{ν+1}^{ab}`, written additively. -/
def transfer (ν : ℕ) :
    Additive (TopologicalAbelianization (S.subgroup ν)) →+
      Additive (TopologicalAbelianization (S.subgroup (ν + 1))) :=
  (transferOfLE (S.subgroup_succ_le ν) (S.isOpen_subgroup (ν + 1)) :
    TopologicalAbelianization (S.subgroup ν) →* TopologicalAbelianization (S.subgroup (ν + 1))
    ).toAdditive

/-- `S.transfer ν` is the continuous transfer `TopologicalAbelianization.transferOfLE`. -/
theorem transfer_apply (ν : ℕ) (x : Additive (TopologicalAbelianization (S.subgroup ν))) :
    S.transfer ν x = Additive.ofMul
      (transferOfLE (S.subgroup_succ_le ν) (S.isOpen_subgroup (ν + 1)) x.toMul) :=
  (rfl)

/-- The transfer restricts to a bijection `H_ν^{ab}[ℓ^ν] → H_{ν+1}^{ab}[ℓ^ν]`. -/
theorem bijective_levelMap_transfer (ν : ℕ) :
    Function.Bijective (TateModule.levelMap (p := ℓ) (S.transfer ν) ν) :=
  S.bijective_transfer ν

/-- Conjugation by `g : G` on `H_ν^{ab}`, written additively. -/
def conj (g : G) (ν : ℕ) :
    Additive (TopologicalAbelianization (S.subgroup ν)) →+
      Additive (TopologicalAbelianization (S.subgroup ν)) :=
  (MulDistribMulAction.toMonoidHom (TopologicalAbelianization (S.subgroup ν))
    (ConjAct.toConjAct g)).toAdditive

/-- `S.conj g ν` is the conjugation action of `g` on `H_ν^{ab}`. -/
theorem conj_apply (g : G) (ν : ℕ) (x : Additive (TopologicalAbelianization (S.subgroup ν))) :
    S.conj g ν x = Additive.ofMul (ConjAct.toConjAct g • x.toMul) :=
  (rfl)

/-- Conjugation by `1` is the identity. -/
@[simp]
theorem conj_one (ν : ℕ) (x : Additive (TopologicalAbelianization (S.subgroup ν))) :
    S.conj 1 ν x = x := by
  simp [conj_apply]

/-- Conjugation by `g * h` is conjugation by `h` followed by conjugation by `g`. -/
theorem conj_mul (g h : G) (ν : ℕ) (x : Additive (TopologicalAbelianization (S.subgroup ν))) :
    S.conj (g * h) ν x = S.conj g ν (S.conj h ν x) := by
  simp [conj_apply, mul_smul]

/-- The transfer commutes with conjugation by `G`. -/
theorem transfer_conj (g : G) (ν : ℕ) (x : Additive (TopologicalAbelianization (S.subgroup ν))) :
    S.transfer ν (S.conj g ν x) = S.conj g (ν + 1) (S.transfer ν x) := by
  simp only [transfer_apply, conj_apply, toMul_ofMul]
  rw [transferOfLE_smul]

section LevelCharacter

variable [NeZero ℓ]

/-- A scalar of `ZMod (ℓ ^ ν)` is determined by its action on the level `H_ν^{ab}[ℓ^ν]`, which is
cyclic of order `ℓ ^ ν`. -/
theorem eq_of_forall_smul_eq {ν : ℕ} {c c' : ZMod (ℓ ^ ν)}
    (h : ∀ x : S.Level ν, c • x = c' • x) : c = c' := by
  obtain ⟨y, hy⟩ := IsAddCyclic.exists_generator (α := S.Level ν)
  have horder : addOrderOf y = ℓ ^ ν := by
    rw [addOrderOf_eq_card_of_forall_mem_zmultiples hy, S.card_level ν]
  have hy0 : (c - c').val • y = 0 := by
    rw [← ZMod.smul_eq_val_nsmul, sub_smul, h y, sub_self]
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hy0
  rw [horder] at hdvd
  rw [← sub_eq_zero, ← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)

omit [NeZero ℓ] in
/-- Conjugation by `g` acts on the cyclic level `H_ν^{ab}[ℓ^ν]` as multiplication by a scalar. -/
theorem exists_levelMap_conj_eq_smul (g : G) (ν : ℕ) :
    ∃ c : ZMod (ℓ ^ ν), ∀ x : S.Level ν, TateModule.levelMap (S.conj g ν) ν x = c • x := by
  obtain ⟨m, hm⟩ := AddMonoidHom.map_addCyclic (TateModule.levelMap (p := ℓ) (S.conj g ν) ν)
  exact ⟨m, fun x ↦ by rw [hm x, Int.cast_smul_eq_zsmul]⟩

/-- The scalar by which `g` acts on the level `H_ν^{ab}[ℓ^ν]`. -/
private def levelCharacterAux (ν : ℕ) (g : G) : ZMod (ℓ ^ ν) :=
  (S.exists_levelMap_conj_eq_smul g ν).choose

omit [NeZero ℓ] in
private theorem levelCharacterAux_spec (ν : ℕ) (g : G) (x : S.Level ν) :
    TateModule.levelMap (S.conj g ν) ν x = S.levelCharacterAux ν g • x :=
  (S.exists_levelMap_conj_eq_smul g ν).choose_spec x

private theorem levelCharacterAux_unique (ν : ℕ) (g : G) {c : ZMod (ℓ ^ ν)}
    (hc : ∀ x : S.Level ν, TateModule.levelMap (S.conj g ν) ν x = c • x) :
    c = S.levelCharacterAux ν g :=
  S.eq_of_forall_smul_eq fun x ↦ (hc x).symm.trans (S.levelCharacterAux_spec ν g x)

/-- The **character of the `ν`-th level**: `g ∈ G` acts on the cyclic group `H_ν^{ab}[ℓ^ν]` of
order `ℓ ^ ν` by conjugation as multiplication by `levelCharacter ν g ∈ (ℤ/ℓ^ν)ˣ`
(`levelMap_conj_eq_levelCharacter_smul`). -/
def levelCharacter (ν : ℕ) : G →* (ZMod (ℓ ^ ν))ˣ :=
  MonoidHom.toHomUnits
    { toFun := S.levelCharacterAux ν
      map_one' := (S.levelCharacterAux_unique ν 1 fun x ↦ by
        rw [one_smul]
        exact Subtype.ext (by rw [TateModule.levelMap_apply, S.conj_one])).symm
      map_mul' g h := (S.levelCharacterAux_unique ν (g * h) fun x ↦ by
        rw [mul_comm (S.levelCharacterAux ν g), mul_smul, ← S.levelCharacterAux_spec ν g,
          ← ZMod.map_smul, ← S.levelCharacterAux_spec ν h]
        exact Subtype.ext (by
          rw [TateModule.levelMap_apply, TateModule.levelMap_apply, TateModule.levelMap_apply,
            S.conj_mul])).symm }

/-- **Defining property of the level character**: conjugation by `g` acts on `H_ν^{ab}[ℓ^ν]` as
multiplication by `levelCharacter ν g`. -/
@[simp]
theorem levelMap_conj_eq_levelCharacter_smul (ν : ℕ) (g : G) (x : S.Level ν) :
    TateModule.levelMap (S.conj g ν) ν x = (S.levelCharacter ν g : ZMod (ℓ ^ ν)) • x :=
  S.levelCharacterAux_spec ν g x

/-- The level character is the only scalar by which `g` acts on `H_ν^{ab}[ℓ^ν]`. -/
theorem levelCharacter_unique {ν : ℕ} {g : G} {c : ZMod (ℓ ^ ν)}
    (hc : ∀ x : S.Level ν, TateModule.levelMap (S.conj g ν) ν x = c • x) :
    c = S.levelCharacter ν g :=
  S.levelCharacterAux_unique ν g hc

/-- On a torsion element of order dividing `ℓ ^ ν`, conjugation by `g` is multiplication by the
representative of `levelCharacter ν g`. -/
theorem conj_eq_val_nsmul {ν : ℕ} (g : G) {x : Additive (TopologicalAbelianization (S.subgroup ν))}
    (hx : (ℓ ^ ν) • x = 0) :
    S.conj g ν x = (S.levelCharacter ν g : ZMod (ℓ ^ ν)).val • x := by
  have h := congrArg Subtype.val (S.levelMap_conj_eq_levelCharacter_smul ν g
    ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩)
  rwa [ZMod.smul_eq_val_nsmul, TateModule.levelMap_apply, AddSubgroup.coe_nsmul] at h

/-- **The level characters are compatible**: reducing the character of the `(ν + 1)`-st level
modulo `ℓ ^ ν` gives the character of the `ν`-th level. This is where the transfer condition of a
Kummer sequence enters. -/
theorem castHom_levelCharacter_succ (ν : ℕ) (g : G) :
    ZMod.castHom (pow_dvd_pow ℓ ν.le_succ) (ZMod (ℓ ^ ν))
        (S.levelCharacter (ν + 1) g : ZMod (ℓ ^ (ν + 1))) =
      (S.levelCharacter ν g : ZMod (ℓ ^ ν)) := by
  refine S.levelCharacter_unique fun x ↦ ?_
  -- Compare `g` acting on `x` and on its transfer, which lies in the level `ν + 1`: the transfer
  -- is equivariant and injective on `H_ν^{ab}[ℓ^ν]`.
  apply (S.bijective_levelMap_transfer ν).1
  apply Subtype.ext
  have hx : (ℓ ^ ν) • (x : Additive (TopologicalAbelianization (S.subgroup ν))) = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp x.property
  -- The transfer of `x` is killed by `ℓ ^ ν`, hence lies in the level `ν + 1`.
  have hTx₀ : (ℓ ^ ν) • S.transfer ν x = 0 := by
    rw [← map_nsmul, hx, map_zero]
  have hTx : (ℓ ^ (ν + 1)) • S.transfer ν x = 0 := by
    rw [pow_succ', mul_nsmul', hTx₀, nsmul_zero]
  rw [TateModule.levelMap_apply, TateModule.levelMap_apply, TateModule.levelMap_apply,
    S.transfer_conj, S.conj_eq_val_nsmul g hTx, ZMod.smul_eq_val_nsmul,
    AddSubgroup.coe_nsmul, map_nsmul, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    ← AddSubgroup.torsionBy.mod_self_nsmul' _ (AddSubgroup.torsionBy.nsmul_iff.mpr hTx₀)]

end LevelCharacter

section Character

variable [Fact ℓ.Prime]

/-- The representatives of consecutive level characters are congruent modulo `ℓ ^ ν`. -/
private theorem pow_dvd_val_levelCharacter_sub (g : G) (ν : ℕ) :
    (ℓ : ℤ) ^ ν ∣ ((S.levelCharacter (ν + 1) g : ZMod (ℓ ^ (ν + 1))).val : ℤ) -
      ((S.levelCharacter ν g : ZMod (ℓ ^ ν)).val : ℤ) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_val, ← ZMod.castHom_apply (h := pow_dvd_pow ℓ ν.le_succ),
    castHom_levelCharacter_succ]

/-- The `ℓ`-adic integer whose reductions are the level characters of `g`. -/
private def characterAux (g : G) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
    (fun ν ↦ ((S.levelCharacter ν g : ZMod (ℓ ^ ν)).val : ℤ)) ℓ
    (S.pow_dvd_val_levelCharacter_sub g))

private theorem toZModPow_characterAux (ν : ℕ) (g : G) :
    PadicInt.toZModPow ν (S.characterAux g) = (S.levelCharacter ν g : ZMod (ℓ ^ ν)) := by
  rw [characterAux, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ
    (S.pow_dvd_val_levelCharacter_sub g), Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The **character of a Kummer sequence** `χ : G →* ℤ_ℓˣ`: its reduction modulo `ℓ ^ ν` is the
character by which `G` acts on `H_ν^{ab}[ℓ^ν]` (`toZModPow_character`), and `G` acts on the Tate
module of the Kummer sequence by the scalars `χ(g)` (`smul_eq_character_smul`). -/
def character : G →* ℤ_[ℓ]ˣ :=
  MonoidHom.toHomUnits
    { toFun := S.characterAux
      map_one' := PadicInt.ext_of_toZModPow.mp fun ν ↦ by
        rw [toZModPow_characterAux, map_one, Units.val_one, map_one]
      map_mul' g h := PadicInt.ext_of_toZModPow.mp fun ν ↦ by
        rw [toZModPow_characterAux, map_mul, Units.val_mul, map_mul, toZModPow_characterAux,
          toZModPow_characterAux] }

/-- **The reduction of the character modulo `ℓ ^ ν` is the character of the `ν`-th level.** -/
@[simp]
theorem toZModPow_character (ν : ℕ) (g : G) :
    PadicInt.toZModPow ν (S.character g : ℤ_[ℓ]) = (S.levelCharacter ν g : ZMod (ℓ ^ ν)) :=
  S.toZModPow_characterAux ν g

/-- The character is determined by its reductions: `a = χ(g)` as soon as `a` reduces modulo every
`ℓ ^ ν` to the scalar by which `g` acts on `H_ν^{ab}[ℓ^ν]`. -/
theorem character_unique {g : G} {a : ℤ_[ℓ]}
    (ha : ∀ ν (x : S.Level ν),
      TateModule.levelMap (S.conj g ν) ν x = PadicInt.toZModPow ν a • x) :
    a = S.character g :=
  PadicInt.ext_of_toZModPow.mp fun ν ↦ by
    rw [toZModPow_character, ← S.levelCharacter_unique (ha ν)]

end Character

/-! ### The Tate module -/

section TateModule

/-- The families `(x_ν)` of elements `x_ν ∈ H_ν^{ab}[ℓ^ν]` with `Ver(x_ν) = ℓ x_{ν+1}`. Its
carrier is the Tate module of the Kummer sequence. -/
def tateModuleSubgroup : AddSubgroup (∀ ν, S.Level ν) where
  carrier := {x | ∀ ν, TateModule.levelMap (S.transfer ν) ν (x ν) =
    tateModuleTransition ℓ _ ν (x (ν + 1))}
  zero_mem' ν := by simp
  add_mem' {x y} hx hy ν := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add] at hx hy ⊢
    rw [hx ν, hy ν]
  neg_mem' {x} hx ν := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, map_neg] at hx ⊢
    rw [hx ν]

/-- A family lies in `tateModuleSubgroup` exactly when `Ver(x_ν) = ℓ x_{ν+1}` for every `ν`. -/
theorem mem_tateModuleSubgroup_iff {x : ∀ ν, S.Level ν} :
    x ∈ S.tateModuleSubgroup ↔ ∀ ν, TateModule.levelMap (S.transfer ν) ν (x ν) =
      tateModuleTransition ℓ _ ν (x (ν + 1)) :=
  Iff.rfl

/-- The **Tate module** `T_ℓ(G, (H_ν)) = lim_ν H_ν^{ab}[ℓ^ν]` of a Kummer sequence, the limit along
the maps `x ↦ Ver⁻¹(ℓ x)`: the families `(x_ν)` of elements `x_ν ∈ H_ν^{ab}[ℓ^ν]` with
`Ver(x_ν) = ℓ x_{ν+1}`. -/
def TateModule : Type _ :=
  S.tateModuleSubgroup

namespace TateModule

instance : AddCommGroup S.TateModule :=
  inferInstanceAs (AddCommGroup S.tateModuleSubgroup)

variable {S}

/-- The projection of the Tate module to the level `H_ν^{ab}[ℓ^ν]`. -/
def proj (ν : ℕ) : S.TateModule →+ S.Level ν :=
  (Pi.evalAddMonoidHom (fun ν ↦ S.Level ν) ν).comp S.tateModuleSubgroup.subtype

/-- Consecutive components of a point of the Tate module satisfy `Ver(x_ν) = ℓ x_{ν+1}`. -/
theorem levelMap_transfer_proj (x : S.TateModule) (ν : ℕ) :
    TateModule.levelMap (S.transfer ν) ν (proj ν x) =
      tateModuleTransition ℓ _ ν (proj (ν + 1) x) :=
  -- Unfold `TateModule` to expose the subtype of compatible families carrying `x`.
  (S.mem_tateModuleSubgroup_iff).1 (show S.tateModuleSubgroup from x).property ν

/-- A point of the Tate module is determined by its components. -/
@[ext]
theorem ext {x y : S.TateModule} (h : ∀ ν, proj ν x = proj ν y) : x = y :=
  Subtype.ext (funext h)

/-- The point of the Tate module with prescribed components. -/
def mk (x : ∀ ν, S.Level ν)
    (hx : ∀ ν, TateModule.levelMap (S.transfer ν) ν (x ν) =
      tateModuleTransition ℓ _ ν (x (ν + 1))) : S.TateModule :=
  ⟨x, hx⟩

/-- The components of `mk x hx` are the prescribed `x ν`. -/
@[simp]
theorem proj_mk (x : ∀ ν, S.Level ν)
    (hx : ∀ ν, TateModule.levelMap (S.transfer ν) ν (x ν) =
      tateModuleTransition ℓ _ ν (x (ν + 1))) (ν : ℕ) :
    proj ν (mk x hx) = x ν :=
  (rfl)

section PadicModule

variable [Fact ℓ.Prime]

/-- Scalar multiplication by `ℤ_ℓ`, through the reduction `ℤ_ℓ → ZMod (ℓ ^ ν)` on the `ν`-th
level. -/
instance : SMul ℤ_[ℓ] S.TateModule where
  smul a x := mk (fun ν ↦ PadicInt.toZModPow ν a • proj ν x) fun ν ↦ by
    rw [ZMod.map_smul, levelMap_transfer_proj, TateModule.tateModuleTransition_smul]

/-- The components of `a • x` are the components of `x` scaled by the reductions of `a`. -/
@[simp]
theorem proj_padicInt_smul (a : ℤ_[ℓ]) (x : S.TateModule) (ν : ℕ) :
    proj ν (a • x) = PadicInt.toZModPow ν a • proj ν x :=
  (rfl)

/-- The Tate module of a Kummer sequence is a `ℤ_ℓ`-module. -/
instance : Module ℤ_[ℓ] S.TateModule where
  one_smul x := ext fun ν ↦ by simp
  mul_smul a b x := ext fun ν ↦ by simp [mul_smul]
  smul_zero a := ext fun ν ↦ by simp
  smul_add a x y := ext fun ν ↦ by simp [smul_add]
  add_smul a b x := ext fun ν ↦ by simp [add_smul]
  zero_smul x := ext fun ν ↦ by simp

end PadicModule

/-- The action of `g : G` on the Tate module, by conjugation on each level. -/
instance : SMul G S.TateModule where
  smul g x := mk (fun ν ↦ TateModule.levelMap (S.conj g ν) ν (proj ν x)) fun ν ↦ Subtype.ext <| by
    rw [TateModule.levelMap_apply, TateModule.levelMap_apply, S.transfer_conj,
      ← TateModule.levelMap_apply (p := ℓ) (n := ν), levelMap_transfer_proj,
      ← TateModule.levelMap_apply (p := ℓ) (S.conj g (ν + 1)) ν,
      TateModule.levelMap_tateModuleTransition]

/-- The components of `g • x` are the conjugates by `g` of the components of `x`. -/
@[simp]
theorem proj_smul (g : G) (x : S.TateModule) (ν : ℕ) :
    proj ν (g • x) = TateModule.levelMap (S.conj g ν) ν (proj ν x) :=
  (rfl)

/-- `G` acts on the Tate module of a Kummer sequence by additive maps. -/
instance : DistribMulAction G S.TateModule where
  one_smul x := ext fun ν ↦ Subtype.ext <| by simp
  mul_smul g h x := ext fun ν ↦ Subtype.ext <| by simp [S.conj_mul]
  smul_zero g := ext fun ν ↦ by simp
  smul_add g x y := ext fun ν ↦ by simp

end TateModule

variable [Fact ℓ.Prime]

/-- **`G` acts on the Tate module through the character of the Kummer sequence**: `g` acts as
the scalar `χ(g) ∈ ℤ_ℓˣ`. -/
theorem smul_eq_character_smul (g : G) (x : S.TateModule) :
    g • x = (S.character g : ℤ_[ℓ]) • x :=
  TateModule.ext fun ν ↦ by
    rw [TateModule.proj_smul, TateModule.proj_padicInt_smul, toZModPow_character,
      levelMap_conj_eq_levelCharacter_smul]

/-- The action of `G` on the Tate module is `ℤ_ℓ`-linear. -/
instance : SMulCommClass G ℤ_[ℓ] S.TateModule where
  smul_comm g a x := by
    rw [smul_eq_character_smul, smul_eq_character_smul, smul_comm]

end TateModule

/-! ### Transport of structure -/

section Map

variable {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- The isomorphism `H^{ab} ≃+ (α H)^{ab}` induced by a topological group isomorphism `α`, written
additively. -/
private def abelianizationEquiv (α : G ≃ₜ* G') (H : Subgroup G) :
    Additive (TopologicalAbelianization H) ≃+
      Additive (TopologicalAbelianization (H.map α.toMulEquiv.toMonoidHom)) :=
  (α.ofSubgroups H _ rfl).topologicalAbelianizationCongr.toMulEquiv.toAdditive

private theorem abelianizationEquiv_apply (α : G ≃ₜ* G') (H : Subgroup G)
    (x : Additive (TopologicalAbelianization H)) :
    abelianizationEquiv α H x =
      Additive.ofMul ((α.ofSubgroups H _ rfl).topologicalAbelianizationCongr x.toMul) :=
  (rfl)

private theorem bijective_levelMap_abelianizationEquiv (α : G ≃ₜ* G') (H : Subgroup G) (n : ℕ) :
    Function.Bijective (TateModule.levelMap (p := ℓ) (abelianizationEquiv α H).toAddMonoidHom n) :=
  TauCeti.TateModule.bijective_levelMap_addEquiv _ n

/-- The isomorphism `H^{ab} ≃+ (α H)^{ab}` intertwines conjugation by `g` and by `α g`. -/
private theorem abelianizationEquiv_conj (α : G ≃ₜ* G') (H : Subgroup G) [H.Normal]
    [(H.map α.toMulEquiv.toMonoidHom).Normal] (g : G) (x : TopologicalAbelianization H) :
    (α.ofSubgroups H _ rfl).topologicalAbelianizationCongr (ConjAct.toConjAct g • x) =
      ConjAct.toConjAct (α g) • (α.ofSubgroups H _ rfl).topologicalAbelianizationCongr x := by
  induction x using QuotientGroup.induction_on with | H h => ?_
  rw [MulAction.Quotient.smul_mk, ContinuousMulEquiv.topologicalAbelianizationCongr_mk,
    ContinuousMulEquiv.topologicalAbelianizationCongr_mk, MulAction.Quotient.smul_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [ContinuousMulEquiv.coe_ofSubgroups_apply, ConjAct.Subgroup.val_conj_smul,
    ConjAct.Subgroup.val_conj_smul, ContinuousMulEquiv.coe_ofSubgroups_apply,
    ConjAct.toConjAct_smul, ConjAct.toConjAct_smul, map_mul, map_mul, map_inv]

omit [IsTopologicalGroup G'] in
private theorem isOpen_map_subgroup (α : G ≃ₜ* G') (ν : ℕ) :
    IsOpen ((S.subgroup ν).map α.toMulEquiv.toMonoidHom : Set G') := by
  rw [Subgroup.coe_map]
  exact α.toHomeomorph.isOpenMap _ (S.isOpen_subgroup ν)

/-- The transfer between the images of `H_ν` and `H_{ν+1}` under `α` restricts to a bijection of
`ℓ ^ ν`-torsion, by naturality of the transfer. -/
private theorem bijective_levelMap_transferOfLE_map (α : G ≃ₜ* G') (ν : ℕ) :
    haveI : ((S.subgroup (ν + 1)).map α.toMulEquiv.toMonoidHom).FiniteIndex :=
      Subgroup.FiniteIndex.map_of_surjective _ α.surjective
    Function.Bijective (TateModule.levelMap (p := ℓ)
      (transferOfLE (Subgroup.map_mono (S.subgroup_succ_le ν)) (S.isOpen_map_subgroup α (ν + 1)) :
        TopologicalAbelianization ((S.subgroup ν).map α.toMulEquiv.toMonoidHom) →*
          TopologicalAbelianization ((S.subgroup (ν + 1)).map α.toMulEquiv.toMonoidHom)
        ).toAdditive ν) := by
  have : ((S.subgroup (ν + 1)).map α.toMulEquiv.toMonoidHom).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective _ α.surjective
  -- Under the isomorphisms `H^{ab} ≃+ (α H)^{ab}`, this transfer is the transfer of `S`.
  have hcomm : TateModule.levelMap (p := ℓ)
      (transferOfLE (Subgroup.map_mono (S.subgroup_succ_le ν)) (S.isOpen_map_subgroup α (ν + 1)) :
        TopologicalAbelianization ((S.subgroup ν).map α.toMulEquiv.toMonoidHom) →*
          TopologicalAbelianization ((S.subgroup (ν + 1)).map α.toMulEquiv.toMonoidHom)
        ).toAdditive ν ∘
        TateModule.levelMap (abelianizationEquiv α (S.subgroup ν)).toAddMonoidHom ν =
      TateModule.levelMap (abelianizationEquiv α (S.subgroup (ν + 1))).toAddMonoidHom ν ∘
        TateModule.levelMap (S.transfer ν) ν := by
    funext x
    refine Subtype.ext ?_
    simp only [Function.comp_apply, TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom,
      abelianizationEquiv_apply, transfer_apply, MonoidHom.toAdditive_apply_apply]
    exact congrArg Additive.ofMul (transferOfLE_topologicalAbelianizationCongr
      (S.subgroup_succ_le ν) (S.isOpen_subgroup (ν + 1)) α _ _ rfl rfl x.val.toMul)
  rw [← Function.Bijective.of_comp_iff _
    (bijective_levelMap_abelianizationEquiv α (S.subgroup ν) ν), hcomm]
  exact (bijective_levelMap_abelianizationEquiv α (S.subgroup (ν + 1)) ν).comp
    (S.bijective_levelMap_transfer ν)

/-- The **image of a Kummer sequence under a topological group isomorphism** `α : G ≃ₜ* G'`: the
Kummer sequence `(α H_ν)` of `G'`. -/
def map (α : G ≃ₜ* G') : KummerSequence G' ℓ where
  subgroup ν := (S.subgroup ν).map α.toMulEquiv.toMonoidHom
  isOpen_subgroup := S.isOpen_map_subgroup α
  finiteIndex_subgroup ν := Subgroup.FiniteIndex.map_of_surjective _ α.surjective
  subgroup_zero := by
    rw [S.subgroup_zero]
    exact Subgroup.map_top_of_surjective _ α.surjective
  subgroup_succ_le ν := Subgroup.map_mono (S.subgroup_succ_le ν)
  commutator_le ν := by
    rw [← map_commutator_of_surjective (f := α.toMulEquiv.toMonoidHom) α.surjective]
    exact Subgroup.map_mono (S.commutator_le ν)
  isAddCyclic_level ν := isAddCyclic_of_surjective _
    (bijective_levelMap_abelianizationEquiv α (S.subgroup ν) ν).2
  card_level ν := (Nat.card_congr (Equiv.ofBijective _
    (bijective_levelMap_abelianizationEquiv α (S.subgroup ν) ν))).symm.trans (S.card_level ν)
  bijective_transfer := S.bijective_levelMap_transferOfLE_map α

/-- The subgroups of `S.map α` are the images of those of `S`. -/
@[simp]
theorem map_subgroup (α : G ≃ₜ* G') (ν : ℕ) :
    (S.map α).subgroup ν = (S.subgroup ν).map α.toMulEquiv.toMonoidHom :=
  (rfl)

section LevelCharacter

variable [NeZero ℓ]

/-- **Transport of the level characters**: `levelCharacter_{(α H_ν)} ν (α g) =
levelCharacter_{(H_ν)} ν g`. -/
@[simp]
theorem levelCharacter_map (α : G ≃ₜ* G') (ν : ℕ) (g : G) :
    (S.map α).levelCharacter ν (α g) = S.levelCharacter ν g := by
  refine Units.ext ((S.map α).levelCharacter_unique fun x' ↦ ?_).symm
  obtain ⟨x, rfl⟩ := (bijective_levelMap_abelianizationEquiv α (S.subgroup ν) ν).2 x'
  refine Eq.trans ?_ (ZMod.map_smul (TateModule.levelMap (p := ℓ)
    (abelianizationEquiv α (S.subgroup ν)).toAddMonoidHom ν) _ x)
  rw [← S.levelMap_conj_eq_levelCharacter_smul]
  refine Subtype.ext ?_
  -- The level of `S.map α` is not syntactically `TateModuleLevel` of `(S.subgroup ν).map α`, so
  -- `TateModule.levelMap_apply` is applied up to definitional unfolding of `map` instead of `rw`.
  refine ((TateModule.levelMap_apply _ _ _).trans
    (congrArg _ (TateModule.levelMap_apply _ _ _))).trans ?_
  rw [TateModule.levelMap_apply, TateModule.levelMap_apply]
  have : ((S.subgroup ν).map α.toMulEquiv.toMonoidHom).Normal :=
    inferInstanceAs ((S.map α).subgroup ν).Normal
  exact congrArg Additive.ofMul (abelianizationEquiv_conj α (S.subgroup ν) g x.val.toMul).symm

end LevelCharacter

variable [Fact ℓ.Prime] in
/-- **Transport of the character of a Kummer sequence**: for a topological group isomorphism
`α : G ≃ₜ* G'`, the character of the Kummer sequence `(α H_ν)` of `G'` satisfies
`χ_{(α H_ν)} ∘ α = χ_{(H_ν)}`. -/
@[simp]
theorem character_map (α : G ≃ₜ* G') (g : G) :
    (S.map α).character (α g) = S.character g :=
  Units.ext (PadicInt.ext_of_toZModPow.mp fun ν ↦ by
    rw [toZModPow_character, toZModPow_character, levelCharacter_map])

end Map

end KummerSequence

end TauCeti.LocalAnabelian
