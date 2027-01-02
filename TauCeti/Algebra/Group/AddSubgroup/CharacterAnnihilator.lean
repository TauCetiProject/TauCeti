/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.GroupTheory.OrderOfElement.Cauchy

/-!
# The annihilator of an additive subgroup or submodule under a character pairing

Let `R` be a commutative semiring, `V` and `W` additive groups which are `R`-modules,
`L : V →ₗ[R] W →ₗ[R] R` a bilinear pairing and `ψ : AddChar R M` an additive character. For an
additive subgroup `U` of `V`, the *character annihilator*
`U.characterAnnihilator ψ L = {w ∈ W | ψ (L u w) = 1 for all u ∈ U}`
is an additive subgroup of `W`. This is the annihilator that appears in Fourier analysis on a
locally compact module: the Fourier transform of the indicator of `U` for the character pairing
`(v, w) ↦ ψ (L v w)` is a multiple of the indicator of `U.characterAnnihilator ψ L`. For a local
field, `ψ` a nontrivial additive character and `L` a nondegenerate pairing, the annihilator of a
lattice is its dual lattice.

The annihilator is in general not an `R`-submodule: for the real character `x ↦ exp (2πix)` and
the multiplication pairing on `ℝ`, the annihilator of `ℤ` is `ℤ`. However, when `R` is an
`S`-algebra and `U` is an `S`-submodule (for instance an `𝒪[K]`-lattice inside a vector space over
a local field `K`), the annihilator is an `S`-submodule. The results on annihilators use no
topology, nontriviality or nondegeneracy, and allow an arbitrary monoid `M` as the codomain of the
character.

The annihilator of `U` consists of the `w` whose character `v ↦ ψ (L v w)` of `V`
(`LinearMap.pairingChar`) is trivial on `U`. If `ψ` takes values in the units of a ring `A` and
distinct values of `ψ` differ by units, then a finite subquotient of `V` whose points are
separated by these characters has order invertible in `A`.

## Main definitions

* `LinearMap.pairingChar`: the character `v ↦ ψ (L v w)` of `V` attached to `w : W`.
* `AddSubgroup.characterAnnihilator`: the annihilator of `U` for the pairing `ψ ∘ L`.
* `Submodule.characterAnnihilator`: the annihilator of an `S`-submodule, as an `S`-submodule.

## Main results

* `TauCeti.isUnit_natCard_quotient_of_forall_notMem`: a finite subquotient whose points are
  separated by the characters `v ↦ ψ (L v w)` has order invertible in `A`, if distinct values of
  `ψ` differ by units of `A`.
* `AddSubgroup.mem_characterAnnihilator`,
  `AddSubgroup.mem_characterAnnihilator_iff_toSubgroup_le_ker`: the membership criterion, by values
  and by the kernel of `LinearMap.pairingChar`.
* `AddSubgroup.characterAnnihilator_bot`, `AddSubgroup.characterAnnihilator_zero`,
  `AddSubgroup.characterAnnihilator_one`: the trivial subgroup, the zero pairing and the trivial
  character have the whole group as annihilator.
* `AddSubgroup.characterAnnihilator_anti`: the annihilator is antitone in the subgroup.
* `AddSubgroup.characterAnnihilator_compl₂`: precomposing the pairing with a linear map in the
  second variable pulls the annihilator back along that map.
* `AddSubgroup.mem_characterAnnihilator_zmultiples`: the annihilator of the multiples of `v` is
  the set where `ψ (L v ·)` is trivial.
* `AddSubgroup.le_characterAnnihilator_iff`,
  `AddSubgroup.le_characterAnnihilator_characterAnnihilator_flip`: the annihilators for `L` and
  for the transposed pairing `L.flip` form a Galois connection, so each subgroup lies in its
  double annihilator.
* `Submodule.mem_characterAnnihilator`, `Submodule.toAddSubgroup_characterAnnihilator`: the
  membership criterion for the submodule version, whose underlying additive subgroup is
  `AddSubgroup.characterAnnihilator`.
* `Submodule.characterAnnihilator_anti`, `Submodule.le_characterAnnihilator_iff`,
  `Submodule.le_characterAnnihilator_characterAnnihilator_flip`: antitonicity and the Galois
  connection for the submodule version.
-/

public section

variable {R V W W' M : Type*} [CommSemiring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Monoid M]

namespace LinearMap

/-- The character `v ↦ ψ (L v w)` of `V` attached to `w : W` by a pairing `L` and an additive
character `ψ`, written multiplicatively. -/
def pairingChar (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R M) (w : W) : Multiplicative V →* M :=
  (ψ.compAddMonoidHom (L.flip w).toAddMonoidHom).toMonoidHom

@[simp]
theorem pairingChar_apply (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R M) (w : W)
    (v : Multiplicative V) : L.pairingChar ψ w v = ψ (L v.toAdd w) :=
  (rfl)

@[simp]
theorem pairingChar_zero (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R M) : L.pairingChar ψ 0 = 1 := by
  ext v
  simp

/-- The characters attached to `w` are additive in `w`. -/
theorem pairingChar_add {M : Type*} [CommMonoid M] (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R M)
    (w w' : W) : L.pairingChar ψ (w + w') = L.pairingChar ψ w * L.pairingChar ψ w' := by
  ext v
  simp [AddChar.map_add_eq_mul]

/-- The character attached to a difference is the quotient of the characters. -/
theorem pairingChar_sub {M : Type*} [CommGroup M] (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R M)
    (w w' : W) : L.pairingChar ψ (w - w') = L.pairingChar ψ w / L.pairingChar ψ w' := by
  rw [eq_div_iff_mul_eq', ← pairingChar_add, sub_add_cancel]

/-- The value at `v` of the character attached to `w` is the product of the values of those attached
to `w - w'` and to `w'`. Since `R` may be a semiring, this is not the additivity of `ψ` at a
difference. -/
theorem addChar_apply_eq_apply_sub_mul (L : V →ₗ[R] W →ₗ[R] R) (ψ : AddChar R M) (v : V)
    (w w' : W) : ψ (L v w) = ψ (L v (w - w')) * ψ (L v w') := by
  rw [← AddChar.map_add_eq_mul, ← map_add, sub_add_cancel]

end LinearMap

/-- If every element of `P` outside `P'` is separated from `P'` by a character `v ↦ ψ (L v w)`, and
distinct values of `ψ` differ by units of `A`, then the order of a finite subquotient `P / P'` is
invertible in `A`. -/
theorem TauCeti.isUnit_natCard_quotient_of_forall_notMem {A : Type*} [Ring A]
    {L : V →ₗ[R] W →ₗ[R] R} {ψ : AddChar R Aˣ}
    (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) {P P' : AddSubgroup V}
    [Finite (P.toSubgroup ⧸ P'.toSubgroup.subgroupOf P.toSubgroup)]
    (h : ∀ x ∈ P, x ∉ P' → ∃ w, ψ (L x w) ≠ 1 ∧ ∀ x' ∈ P', ψ (L x' w) = 1) :
    IsUnit (Nat.card (P.toSubgroup ⧸ P'.toSubgroup.subgroupOf P.toSubgroup) : A) := by
  refine TauCeti.isUnit_natCard_of_forall_exists_isUnit_sub_one fun c hc ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Multiplicative.mem_toSubgroup] at hc
  obtain ⟨w, hw, hw'⟩ := h _ ((Multiplicative.mem_toSubgroup _ _).1 x.property) hc
  -- The character of `w` is trivial on `P'`, so it descends to `P / P'`.
  refine ⟨(Units.coeHom A).comp <| QuotientGroup.lift _ ((L.pairingChar ψ w).comp
    P.toSubgroup.subtype) fun y hy ↦ ?_, by simpa using hψ _ hw⟩
  simpa using hw' _ ((Multiplicative.mem_toSubgroup _ _).1 (Subgroup.mem_subgroupOf.1 hy))

namespace AddSubgroup

/-- The annihilator `{w | ψ (L u w) = 1 for all u ∈ U}` of an additive subgroup `U` of `V` for the
character pairing `(v, w) ↦ ψ (L v w)`, as an additive subgroup of `W`. -/
def characterAnnihilator (U : AddSubgroup V) (ψ : AddChar R M) (L : V →ₗ[R] W →ₗ[R] R) :
    AddSubgroup W where
  carrier := {w | ∀ u ∈ U, ψ (L u w) = 1}
  add_mem' {w w'} hw hw' u hu := by
    rw [map_add, AddChar.map_add_eq_mul, hw u hu, hw' u hu, one_mul]
  zero_mem' u _ := by rw [map_zero, AddChar.map_zero_eq_one]
  neg_mem' {w} hw u hu :=
    ψ.map_eq_one_of_add_eq_zero (hw u hu) (by rw [← map_add, neg_add_cancel, map_zero])

variable {U U' : AddSubgroup V} {ψ : AddChar R M} {L : V →ₗ[R] W →ₗ[R] R} {w : W}

@[simp]
theorem mem_characterAnnihilator :
    w ∈ U.characterAnnihilator ψ L ↔ ∀ u ∈ U, ψ (L u w) = 1 :=
  Iff.rfl

/-- The annihilator of `U` consists of the `w` whose character `v ↦ ψ (L v w)` is trivial on `U`. -/
theorem mem_characterAnnihilator_iff_toSubgroup_le_ker :
    w ∈ U.characterAnnihilator ψ L ↔ U.toSubgroup ≤ (L.pairingChar ψ w).ker := by
  simp [IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_ker, Multiplicative.forall]

theorem coe_characterAnnihilator :
    (U.characterAnnihilator ψ L : Set W) = {w | ∀ u ∈ U, ψ (L u w) = 1} :=
  Set.ext fun _ ↦ mem_characterAnnihilator

/-- The annihilator of the trivial subgroup is everything. -/
@[simp]
theorem characterAnnihilator_bot : (⊥ : AddSubgroup V).characterAnnihilator ψ L = ⊤ := by
  ext w
  simp

/-- For the zero pairing every subgroup has the whole group as annihilator. -/
@[simp]
theorem characterAnnihilator_zero : U.characterAnnihilator ψ (0 : V →ₗ[R] W →ₗ[R] R) = ⊤ := by
  ext w
  simp

/-- For the trivial character every subgroup has the whole group as annihilator. -/
@[simp]
theorem characterAnnihilator_one : U.characterAnnihilator (1 : AddChar R M) L = ⊤ := by
  ext w
  simp

/-- The annihilator is antitone: a larger subgroup has a smaller annihilator. -/
theorem characterAnnihilator_anti (h : U ≤ U') :
    U'.characterAnnihilator ψ L ≤ U.characterAnnihilator ψ L :=
  fun _ hw u hu ↦ hw u (h hu)

/-- Precomposing the pairing with a linear map `T` in the second variable pulls the annihilator
back along `T`. -/
theorem characterAnnihilator_compl₂ (U : AddSubgroup V) (ψ : AddChar R M)
    (L : V →ₗ[R] W →ₗ[R] R) (T : W' →ₗ[R] W) :
    U.characterAnnihilator ψ (L.compl₂ T) =
      (U.characterAnnihilator ψ L).comap T.toAddMonoidHom := by
  ext w
  simp

/-- The annihilator of the multiples of `v` is the set where `ψ (L v ·)` is trivial. This is
tagged `simp high` so that it fires before the general `mem_characterAnnihilator`. -/
@[simp high]
theorem mem_characterAnnihilator_zmultiples {v : V} :
    w ∈ (zmultiples v).characterAnnihilator ψ L ↔ ψ (L v w) = 1 := by
  refine ⟨fun h ↦ h v (mem_zmultiples v), fun h ↦ ?_⟩
  have hnat (n : ℕ) : ψ (L (n • v) w) = 1 := by
    rw [map_nsmul, LinearMap.smul_apply, AddChar.map_nsmul_eq_pow, h, one_pow]
  intro u hu
  -- Write `u = n • v` or `u = -(n • v)`; the negative multiple cancels against `n • v`.
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, u = n • v ∨ u = -(n • v) := by
    obtain ⟨k, rfl⟩ := mem_zmultiples_iff.mp hu
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k <;> exact ⟨n, by simp⟩
  · exact hnat n
  · refine ψ.map_eq_one_of_add_eq_zero (hnat n) ?_
    rw [← LinearMap.add_apply, ← map_add, neg_add_cancel, map_zero, LinearMap.zero_apply]

/-- A subgroup `A` of `W` lies in the annihilator of `U` for `L` exactly when `U` lies in the
annihilator of `A` for the transposed pairing `L.flip`. -/
theorem le_characterAnnihilator_iff {A : AddSubgroup W} :
    A ≤ U.characterAnnihilator ψ L ↔ U ≤ A.characterAnnihilator ψ L.flip :=
  ⟨fun h _ hu _ ha ↦ h ha _ hu, fun h _ ha _ hu ↦ h hu _ ha⟩

/-- Every subgroup lies in its double annihilator, taken first for `L` and then for the
transposed pairing `L.flip`. -/
theorem le_characterAnnihilator_characterAnnihilator_flip (U : AddSubgroup V) (ψ : AddChar R M)
    (L : V →ₗ[R] W →ₗ[R] R) :
    U ≤ (U.characterAnnihilator ψ L).characterAnnihilator ψ L.flip :=
  le_characterAnnihilator_iff.mp le_rfl

end AddSubgroup

namespace Submodule

variable {S : Type*} [CommRing S] [Algebra S R] [Module S V] [IsScalarTower S R V] [Module S W]
  [IsScalarTower S R W]

/-- The annihilator `{w | ψ (L u w) = 1 for all u ∈ U}` of an `S`-submodule `U` of `V` for the
character pairing `(v, w) ↦ ψ (L v w)`, where `R` is an `S`-algebra, as an `S`-submodule of `W`.
Its underlying additive subgroup is `AddSubgroup.characterAnnihilator`. -/
def characterAnnihilator (U : Submodule S V) (ψ : AddChar R M) (L : V →ₗ[R] W →ₗ[R] R) :
    Submodule S W where
  toAddSubmonoid := (U.toAddSubgroup.characterAnnihilator ψ L).toAddSubmonoid
  smul_mem' s w hw u hu := by
    have h : L u (s • w) = L (s • u) w := by
      rw [← algebraMap_smul R s w, ← algebraMap_smul R s u, map_smul, map_smul,
        LinearMap.smul_apply]
    exact h ▸ hw (s • u) (U.smul_mem s hu)

variable {U : Submodule S V} {ψ : AddChar R M} {L : V →ₗ[R] W →ₗ[R] R} {w : W}

@[simp]
theorem mem_characterAnnihilator :
    w ∈ U.characterAnnihilator ψ L ↔ ∀ u ∈ U, ψ (L u w) = 1 :=
  Iff.rfl

@[simp]
theorem toAddSubgroup_characterAnnihilator :
    (U.characterAnnihilator ψ L).toAddSubgroup = U.toAddSubgroup.characterAnnihilator ψ L :=
  AddSubgroup.ext fun _ ↦ Iff.rfl

theorem coe_characterAnnihilator :
    (U.characterAnnihilator ψ L : Set W) = {w | ∀ u ∈ U, ψ (L u w) = 1} :=
  Set.ext fun _ ↦ mem_characterAnnihilator

/-- The annihilator is antitone: a larger submodule has a smaller annihilator. -/
theorem characterAnnihilator_anti {U' : Submodule S V} (h : U ≤ U') :
    U'.characterAnnihilator ψ L ≤ U.characterAnnihilator ψ L :=
  fun _ hw u hu ↦ hw u (h hu)

/-- A submodule `A` of `W` lies in the annihilator of `U` for `L` exactly when `U` lies in the
annihilator of `A` for the transposed pairing `L.flip`. -/
theorem le_characterAnnihilator_iff {A : Submodule S W} :
    A ≤ U.characterAnnihilator ψ L ↔ U ≤ A.characterAnnihilator ψ L.flip :=
  ⟨fun h _ hu _ ha ↦ h ha _ hu, fun h _ ha _ hu ↦ h hu _ ha⟩

/-- Every submodule lies in its double annihilator, taken first for `L` and then for the
transposed pairing `L.flip`. -/
theorem le_characterAnnihilator_characterAnnihilator_flip (U : Submodule S V) (ψ : AddChar R M)
    (L : V →ₗ[R] W →ₗ[R] R) :
    U ≤ (U.characterAnnihilator ψ L).characterAnnihilator ψ L.flip :=
  le_characterAnnihilator_iff.mp le_rfl

end Submodule
