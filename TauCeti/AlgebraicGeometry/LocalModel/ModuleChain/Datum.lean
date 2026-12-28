/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Group.Units.Conjugation
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RingTheory.IntegralOrder.Maximal
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.Algebra.Module.Lattice.Prufer
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# EL data

Let `O` be a commutative ring with fraction field `K`, for instance the integers of a local field,
let `B` be a finite-dimensional semisimple `K`-algebra whose centre is a field, and let `V` be a
finite-dimensional `B`-module. An *EL datum* `(B, V, O_B, 𝓛)` consists of a maximal order `O_B` of
`B` and a chain `𝓛` of `O_B`-lattices in `V`: a nonempty set of lattices which is totally
ordered by inclusion and is mapped into itself by every `b ∈ Bˣ` which normalizes `O_B`. It is the
linear algebra input of the local models of Rapoport and Zink for the group `GL_B(V)`. The set `𝓛`
prescribes the level structure, and the action of the normalizer of `O_B` expresses its
periodicity.

The definition makes sense for every field `K` over `O`, every ring `B` over `K` and every
`B`-module `V`, and the hypotheses on `O`, `K`, `B` and `V` are added where they are needed.

## Main definitions

* `TauCeti.ELDatum O K B V`: EL data.
* `TauCeti.ELDatum.Lattice`: the lattices of the datum, a linearly ordered set.
* `TauCeti.ELDatum.normalizer`: the units of `B` normalizing the order `O_B`. They act on the
  lattices by order automorphisms.
* `TauCeti.ELDatum.homothety`: over a valuation ring `O`, the datum `B = K`, `O_B = O` with
  `𝓛 = {c Λ | c ∈ Kˣ}` for a lattice `Λ`.

## Main results

* `TauCeti.ELDatum.Lattice.mem_order_iff`: if `B` acts faithfully on `V` and `K` acts on `V` through
  `B`, then `O_B` is the set of elements of `B` preserving any given lattice of the datum.
* `TauCeti.ELDatum.Lattice.linearMap_ext`: a `B`-linear endomorphism of `V` is determined by its
  restriction to one lattice.
* `TauCeti.ELDatum.Lattice.exists_pow_smul_le_of_mem_maximalIdeal`: over a discrete valuation ring
  `O`, multiplication by a power of an element of the maximal ideal maps a given lattice into any
  other one.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Definitions 3.1 and 3.18.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Appendix to Lecture 21.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- An *EL datum* `(B, V, O_B, 𝓛)` over a ring `O` and a field `K` which is an `O`-algebra: a
maximal `O`-order `O_B` in the `K`-algebra `B`, and a nonempty set `𝓛` of `O_B`-lattices in the
`B`-module `V` which is totally ordered by inclusion and stable under the units of `B` normalizing
`O_B`.

In the applications `K` is the fraction field of `O`. The scalar tower conditions then imply that
`K` acts on `V` through `B`. -/
@[ext]
structure ELDatum (O K B V : Type*) [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
    [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
    [IsScalarTower O K V] [IsScalarTower O B V] where
  /-- The order `O_B` in `B`. -/
  order : Subalgebra O B
  /-- The order `O_B` is a maximal order. -/
  isMaximalOrder : IntegralOrder.IsMaximalOrder K order
  /-- The set `𝓛` of lattices. -/
  lattices : Set (Submodule O V)
  /-- There is at least one lattice. -/
  nonempty : lattices.Nonempty
  /-- The members of `𝓛` are lattices in `V`. -/
  isFullLattice : ∀ Λ ∈ lattices, Λ.IsFullLattice K
  /-- The members of `𝓛` are stable under `O_B`. -/
  smul_mem_of_mem : ∀ Λ ∈ lattices, ∀ a ∈ order, ∀ v ∈ Λ, a • v ∈ Λ
  /-- The set `𝓛` is totally ordered by inclusion. -/
  isChain : IsChain (· ≤ ·) lattices
  /-- The set `𝓛` is stable under the units of `B` normalizing `O_B`. -/
  units_smul_mem : ∀ b ∈ (Subalgebra.toSubmodule order).conjStabilizer, ∀ Λ ∈ lattices,
    b • Λ ∈ lattices

namespace ELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] (D : ELDatum O K B V)

/-- The units of `B` which normalize the order `O_B` of an EL datum. -/
abbrev normalizer : Subgroup Bˣ :=
  (Subalgebra.toSubmodule D.order).conjStabilizer

/-- A nonzero element of `O` is a unit of `B` which normalizes `O_B`. -/
theorem exists_normalizer_eq_algebraMap [FaithfulSMul O K] {c : O} (hc : c ≠ 0) :
    ∃ b : D.normalizer, ((b : Bˣ) : B) = algebraMap O B c := by
  let b : Bˣ := Units.map (algebraMap K B).toMonoidHom
    (Units.mk0 (algebraMap O K c)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).2 hc))
  have hb : (b : B) = algebraMap O B c := (IsScalarTower.algebraMap_apply O K B c).symm
  have hcomm (y : B) : Commute (b : B) y := hb ▸ Algebra.commutes c y
  refine ⟨⟨b, Submodule.mem_conjStabilizer_iff.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩, hb⟩
  · simpa [(hcomm y).eq] using hy
  · simpa [mul_assoc, ← (hcomm y).eq] using hy

/-- The lattices of an EL datum, as a type. -/
@[ext]
structure Lattice where
  /-- The `O`-submodule of `V` underlying a lattice of an EL datum. -/
  toSubmodule : Submodule O V
  /-- The submodule is a member of `𝓛`. -/
  toSubmodule_mem : toSubmodule ∈ D.lattices

namespace Lattice

variable {D}

theorem toSubmodule_injective : Function.Injective (toSubmodule : D.Lattice → Submodule O V) :=
  fun _ _ ↦ Lattice.ext

/-- The lattices of an EL datum are ordered by inclusion. -/
instance : PartialOrder D.Lattice :=
  .lift toSubmodule toSubmodule_injective

/-- Any two lattices of an EL datum are comparable. -/
noncomputable instance : LinearOrder D.Lattice where
  le_total Λ Λ' := D.isChain.total Λ.toSubmodule_mem Λ'.toSubmodule_mem
  toDecidableLE := Classical.decRel _

@[simp]
theorem toSubmodule_le_toSubmodule {Λ Λ' : D.Lattice} :
    Λ.toSubmodule ≤ Λ'.toSubmodule ↔ Λ ≤ Λ' :=
  Iff.rfl

instance : Nonempty D.Lattice :=
  D.nonempty.elim fun Λ hΛ ↦ ⟨⟨Λ, hΛ⟩⟩

instance (Λ : D.Lattice) : Λ.toSubmodule.IsFullLattice K :=
  D.isFullLattice _ Λ.toSubmodule_mem

instance (Λ : D.Lattice) : Module.Finite O Λ.toSubmodule :=
  Submodule.IsLattice.finite K Λ.toSubmodule

/-- The lattices of an EL datum over a Prüfer domain `O` contained in `K`, for instance over a
discrete valuation ring with fraction field `K`, are projective. -/
instance [IsDomain O] [IsPruferDomain O] [FaithfulSMul O K] (Λ : D.Lattice) :
    Module.Projective O Λ.toSubmodule :=
  Submodule.IsLattice.projective K Λ.toSubmodule

/-- The lattices of an EL datum are stable under the order `O_B`. -/
theorem smul_mem (Λ : D.Lattice) {a : B} (ha : a ∈ D.order) {v : V} (hv : v ∈ Λ.toSubmodule) :
    a • v ∈ Λ.toSubmodule :=
  D.smul_mem_of_mem _ Λ.toSubmodule_mem a ha v hv

instance : SMul D.normalizer D.Lattice where
  smul b Λ := ⟨(b : Bˣ) • Λ.toSubmodule, D.units_smul_mem b b.property _ Λ.toSubmodule_mem⟩

@[simp]
theorem toSubmodule_smul (b : D.normalizer) (Λ : D.Lattice) :
    (b • Λ).toSubmodule = (b : Bˣ) • Λ.toSubmodule :=
  rfl

/-- The units of `B` normalizing `O_B` act on the lattices of an EL datum, by `Λ ↦ b Λ`. -/
instance : MulAction D.normalizer D.Lattice where
  one_smul Λ := Lattice.ext <| by rw [toSubmodule_smul, Subgroup.coe_one, one_smul]
  mul_smul b c Λ := Lattice.ext <| by simp only [toSubmodule_smul, Subgroup.coe_mul, mul_smul]

/-- The normalizer of `O_B` acts on the lattices by order automorphisms. -/
@[simp]
theorem smul_le_smul_iff (b : D.normalizer) {Λ Λ' : D.Lattice} : b • Λ ≤ b • Λ' ↔ Λ ≤ Λ' := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_smul, toSubmodule_smul,
    ← toSubmodule_le_toSubmodule (Λ := Λ)]
  -- Here `Bˣ` acts on submodules through `B`, and in the lemma as a group acting on `V`. The two
  -- actions agree by definition (`Units.smul_def`), but not syntactically, so `rw` does not apply.
  exact Submodule.pointwise_smul_le_pointwise_smul_iff

/-- The inclusion `b Λ ≤ Λ'` says that multiplication by `b` maps `Λ` into `Λ'`. -/
theorem smul_le_iff {b : D.normalizer} {Λ Λ' : D.Lattice} :
    b • Λ ≤ Λ' ↔ ∀ v ∈ Λ.toSubmodule, ((b : Bˣ) : B) • v ∈ Λ'.toSubmodule := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_smul, Units.smul_def, Submodule.pointwise_smul_def,
    Submodule.map_le_iff_le_comap, le_iff_mem_imp_mem]
  simp

/-- If `B` acts faithfully on `V` and `K` acts on `V` through `B`, which is automatic if `K` is the
fraction field of `O`, the maximal order `O_B` consists of the elements of `B` which preserve a
given lattice of the datum. -/
theorem mem_order_iff [IsScalarTower K B V] [FaithfulSMul B V]
    (Λ : D.Lattice) {b : B} : b ∈ D.order ↔ ∀ v ∈ Λ.toSubmodule, b • v ∈ Λ.toSubmodule :=
  D.isMaximalOrder.mem_iff_forall_smul_mem Λ.toSubmodule fun _ ha _ hv ↦ Λ.smul_mem ha hv

/-- A `B`-linear endomorphism of `V` is determined by its restriction to one lattice. -/
theorem linearMap_ext [IsFractionRing O K] (Λ : D.Lattice) {f g : Module.End B V}
    (h : ∀ v ∈ Λ.toSubmodule, f v = g v) : f = g := by
  have := IsDomain.of_faithfulSMul O K
  have := Module.IsTorsionFree.trans_faithfulSMul O K V
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨c, hc, hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K Λ.toSubmodule
    Submodule.IsFullLattice.span_eq_top v
  refine smul_right_injective V hc ?_
  simpa only [LinearMap.map_smul_of_tower] using h _ hcv

/-- An element of `O_B` which normalizes `O_B` maps every lattice into itself. -/
theorem smul_le_self {b : D.normalizer} (hb : ((b : Bˣ) : B) ∈ D.order) (Λ : D.Lattice) :
    b • Λ ≤ Λ :=
  smul_le_iff.2 fun _ hv ↦ Λ.smul_mem hb hv

/-- An inclusion into `b Λ` is an inclusion of the translate by `b⁻¹` into `Λ`. -/
theorem le_smul_iff {b : D.normalizer} {Λ Λ' : D.Lattice} : Λ' ≤ b • Λ ↔ b⁻¹ • Λ' ≤ Λ := by
  rw [← smul_le_smul_iff b (Λ := b⁻¹ • Λ'), smul_inv_smul]

/-- Multiplication by a unit normalizing `O_B` preserves immediate predecessors. -/
@[simp]
theorem smul_covBy_smul_iff (b : D.normalizer) {Λ Λ' : D.Lattice} : b • Λ ⋖ b • Λ' ↔ Λ ⋖ Λ' :=
  -- `e Λ` is `b • Λ` by definition of `MulAction.toPerm`
  let e : D.Lattice ≃o D.Lattice := ⟨MulAction.toPerm b, smul_le_smul_iff b⟩
  apply_covBy_apply_iff e

/-- If `b` is the image of an element of the maximal ideal of a discrete valuation ring `O`, the
lattices `b ^ n Λ` become arbitrarily small. -/
theorem exists_pow_smul_le_of_mem_maximalIdeal [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O K] {c : O} (hc : c ∈ IsLocalRing.maximalIdeal O) {b : D.normalizer}
    (hb : ((b : Bˣ) : B) = algebraMap O B c) (Λ Λ' : D.Lattice) : ∃ n : ℕ, b ^ n • Λ ≤ Λ' := by
  obtain ⟨n, hn⟩ := Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le K Λ'.toSubmodule
    (Submodule.IsLattice.fg K Λ.toSubmodule)
  refine ⟨n, smul_le_iff.2 fun v hv ↦ ?_⟩
  have h : (((b ^ n : D.normalizer) : Bˣ) : B) = algebraMap O B (c ^ n) := by simp [hb]
  rw [h, algebraMap_smul]
  exact hn (Submodule.smul_mem_smul (Ideal.pow_mem_pow hc n) hv)

end Lattice

section Homothety

variable [IsDomain O] [ValuationRing O] [IsFractionRing O K]

/-- The scalar multiples `c Λ`, `c ∈ Kˣ`, of a lattice `Λ` in a vector space over the fraction field
`K` of a valuation ring `O` form an EL datum for `B = K` and `O_B = O`. When `O` is a discrete
valuation ring with uniformizer `π`, they are the lattices `πⁱ Λ`, and this is the datum of
`GL(V)` at hyperspecial level. -/
def homothety (Λ : Submodule O V) [Λ.IsFullLattice K] : ELDatum O K K V where
  order := ⊥
  isMaximalOrder := IntegralOrder.isMaximalOrder_bot
  lattices := Set.range fun c : Kˣ ↦ c • Λ
  nonempty := Set.range_nonempty _
  isFullLattice := by
    rintro _ ⟨c, rfl⟩
    infer_instance
  smul_mem_of_mem := by
    rintro _ ⟨c, rfl⟩ a ha v hv
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 ha
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ r hv
  isChain := by
    have key (c c' : Kˣ) (h : IsLocalization.IsInteger O (↑c⁻¹ * c' : K)) : c' • Λ ≤ c • Λ := by
      obtain ⟨r, hr⟩ := h
      calc c' • Λ = c • (c⁻¹ * c') • Λ := by rw [← mul_smul, mul_inv_cancel_left]
        _ = c • r • Λ :=
          congrArg (c • ·) <| Submodule.units_smul_eq_smul_of_val_eq (by simpa using hr.symm) Λ
        _ ≤ c • Λ :=
          -- The action of `Kˣ` through `K` agrees by definition with the one in the lemma.
          Submodule.pointwise_smul_le_pointwise_smul_iff.2 (Λ.smul_le_self_of_tower r)
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ -
    rcases ValuationRing.isInteger_or_isInteger O (↑c⁻¹ * c' : K) with h | h
    · exact .inr (key c c' h)
    · exact .inl (key c' c (by simpa [mul_comm] using h))
  units_smul_mem := by
    rintro b - _ ⟨c, rfl⟩
    exact ⟨b * c, mul_smul b c Λ⟩

@[simp]
theorem mem_lattices_homothety {Λ Λ' : Submodule O V} [Λ.IsFullLattice K] :
    Λ' ∈ (homothety (K := K) Λ).lattices ↔ ∃ c : Kˣ, c • Λ = Λ' :=
  Iff.rfl

@[simp]
theorem order_homothety (Λ : Submodule O V) [Λ.IsFullLattice K] :
    (homothety (K := K) Λ).order = ⊥ :=
  (rfl)

end Homothety

end ELDatum

end TauCeti
