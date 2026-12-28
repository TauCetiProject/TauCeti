/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Subgroups of a product of groups

For a family of subgroups `H : ∀ i, Subgroup (G i)`, Mathlib defines `Subgroup.pi Set.univ H` as
the subgroup of `∀ i, G i` whose `i`-th coordinate lies in `H i`, and `Equiv.Set.univPi` identifies
its underlying set with `∀ i, H i`. This file upgrades that equivalence to the group isomorphism
`Subgroup.piEquiv` (and additive group isomorphism `AddSubgroup.piEquiv`), the dependent-product
analogue of `Subgroup.prodEquiv`, and deduces over a finite index type that `Subgroup.pi Set.univ H`
has order `∏ i, #(H i)` (`Subgroup.card_pi`; compare Mathlib's `Subgroup.index_pi` for the index of
a family of subgroups of a single group).

Commuting an element of a normal subgroup with a tuple supported at one coordinate produces
an element of the subgroup supported at that coordinate.

## Main definitions and results

* `Subgroup.Normal.commutator_map_eval_le_comap_mulSingle` lifts commutators of a projection
  to elements of the normal subgroup supported at that coordinate.

* `Subgroup.piEquiv`, `AddSubgroup.piEquiv`: `Subgroup.pi Set.univ H ≃* ∀ i, H i` and
  `AddSubgroup.pi Set.univ H ≃+ ∀ i, H i`.
* `Subgroup.coe_piEquiv_apply`, `Subgroup.coe_piEquiv_symm_apply` (and additive forms):
  characteristic `simp` lemmas for evaluating `piEquiv` and its inverse.
* `TauCeti.subgroup_pi_subgroupOf_pi`, `TauCeti.addSubgroup_pi_addSubgroupOf_pi`:
  restriction to a product subgroup is coordinatewise under `piEquiv`.
* `Subgroup.card_pi`, `AddSubgroup.card_pi`:
  `Nat.card (Subgroup.pi Set.univ H) = ∏ i, Nat.card (H i)`.
* `Set.subgroup_pi_univ_eq_pi`, `Set.addSubgroup_pi_univ_eq_pi`: if `H i = ⊤` for all `i ∉ I`,
  then `Subgroup.pi Set.univ H = Subgroup.pi I H`.
* `Subgroup.comap_pi_sup_zpowers`: adjoining an element can enlarge a single coordinate of
  a product subgroup pulled back along a homomorphism, even if the map is not surjective.
* `Subgroup.pi_normal`: a product of normal subgroups is normal.
* `Subgroup.pi_inf`, `Subgroup.pi_sup`: products of subgroups commute with intersections, and with
  joins when one family is normal.
* `Subgroup.forall_exists_mul_inv_comp_mem_iff`: tuples of cosets of `P` pull back surjectively
  along a map of index types `ζ` exactly if `P` is the whole group or `ζ` is injective.
* `Subgroup.map_piMap_pi`, `MonoidHom.ker_piMap`, `MonoidHom.range_piMap` (and additive forms):
  images, kernels and ranges under a product of homomorphisms `MonoidHom.piMap` are computed
  coordinatewise.
* `AddSubgroup.mem_of_single_one_mem`: over a finite index type, an additive subgroup of `ι → ℤ`
  that contains the unit vectors contains every vector.
-/

public section

namespace Subgroup

section PiEquiv

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- The product subgroup `Subgroup.pi Set.univ H` is isomorphic to the dependent product
`∀ i, H i`, the `Pi` analogue of `Subgroup.prodEquiv`. -/
@[to_additive
/-- The product additive subgroup `AddSubgroup.pi Set.univ H` is isomorphic to the dependent
product `∀ i, H i`, the `Pi` analogue of `AddSubgroup.prodEquiv`. -/]
def piEquiv (H : ∀ i, Subgroup (G i)) : Subgroup.pi Set.univ H ≃* ∀ i, H i :=
  { Equiv.Set.univPi fun i ↦ (H i : Set (G i)) with
    map_mul' := fun _ _ ↦ rfl }

/-- The `i`-th coordinate of `Subgroup.piEquiv H x` coerces to `(x : ∀ i, G i) i`. -/
@[to_additive (attr := simp)
/-- The `i`-th coordinate of `AddSubgroup.piEquiv H x` coerces to `(x : ∀ i, G i) i`. -/]
theorem coe_piEquiv_apply (H : ∀ i, Subgroup (G i)) (x : Subgroup.pi Set.univ H) (i : ι) :
    (piEquiv H x i : G i) = (x : ∀ i, G i) i :=
  (rfl)

/-- `(Subgroup.piEquiv H).symm x` coerces to the function `fun i ↦ (x i : G i)`. -/
@[to_additive (attr := simp)
/-- `(AddSubgroup.piEquiv H).symm x` coerces to the function `fun i ↦ (x i : G i)`. -/]
theorem coe_piEquiv_symm_apply (H : ∀ i, Subgroup (G i)) (x : ∀ i, H i) :
    ((piEquiv H).symm x : ∀ i, G i) = fun i ↦ (x i : G i) :=
  (rfl)

end PiEquiv

section Card

variable {η : Type*} {f : η → Type*} [∀ i, Group (f i)]

/-- The product of a finite family of subgroups has the product of their orders. -/
@[to_additive /-- The product of a finite family of additive subgroups has the product of their
orders. -/]
theorem card_pi [Fintype η] (H : ∀ i, Subgroup (f i)) :
    Nat.card (Subgroup.pi Set.univ H) = ∏ i, Nat.card (H i) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr (piEquiv H).toEquiv

end Card

section PiMap

variable {η : Type*} {f : η → Type*} [∀ i, Group (f i)]

/-- A product of normal subgroups is normal. -/
@[to_additive /-- A product of normal additive subgroups is normal. -/]
instance pi_normal (I : Set η) (H : ∀ i, Subgroup (f i)) [hH : ∀ i, (H i).Normal] :
    (pi I H).Normal :=
  ⟨fun x hx y i hi ↦ (hH i).conj_mem (x i) (hx i hi) (y i)⟩

/-- The product of the intersections of two families of subgroups is the intersection of their
products. -/
@[to_additive /-- The product of the intersections of two families of additive subgroups is the
intersection of their products. -/]
theorem pi_inf (I : Set η) (H K : ∀ i, Subgroup (f i)) :
    pi I (fun i ↦ H i ⊓ K i) = pi I H ⊓ pi I K :=
  SetLike.coe_injective Set.pi_inter_distrib

/-- The product of the joins of two families of subgroups is the join of their products, provided
each subgroup of the second family is normal, for instance in a product of commutative groups. -/
@[to_additive /-- The product of the joins of two families of additive subgroups is the join of
their products, provided each additive subgroup of the second family is normal, for instance in a
product of additive commutative groups. -/]
theorem pi_sup (H K : ∀ i, Subgroup (f i)) [∀ i, (K i).Normal] :
    pi Set.univ (fun i ↦ H i ⊔ K i) = pi Set.univ H ⊔ pi Set.univ K := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (fun x hx i hi ↦ mem_sup_left (hx i hi))
    fun x hx i hi ↦ mem_sup_right (hx i hi))
  -- Split each coordinate of `x` as a product of an element of `H i` and one of `K i`.
  choose y hy z hz hyz using fun i ↦ mem_sup_of_normal_right.1 (hx i (Set.mem_univ i))
  have hx : y * z = x := funext fun i ↦ by rw [Pi.mul_apply, hyz]
  exact hx ▸ mul_mem_sup (fun i _ ↦ hy i) fun i _ ↦ hz i

variable {g : η → Type*} [∀ i, Group (g i)]

/-- The image of a product of subgroups under a product of homomorphisms is the product of the
images. -/
@[to_additive /-- The image of a product of additive subgroups under a product of additive
homomorphisms is the product of the images. -/]
theorem map_piMap_pi (φ : ∀ i, f i →* g i) (H : ∀ i, Subgroup (f i)) :
    (pi Set.univ H).map (MonoidHom.piMap φ) = pi Set.univ fun i ↦ (H i).map (φ i) :=
  SetLike.coe_injective (Set.piMap_image_univ_pi (fun i ↦ φ i) fun i ↦ H i)

end PiMap

/-- For a subgroup `P` of `L` and a map `ζ : I → J`, every tuple of right cosets `P g i` indexed by
`I` is of the form `P l (ζ i)` for a tuple `l` indexed by `J` if and only if `P = L` or `ζ` is
injective. -/
@[to_additive
/-- For an additive subgroup `P` of `L` and a map `ζ : I → J`, every tuple of right cosets
`P + g i` indexed by `I` is of the form `P + l (ζ i)` for a tuple `l` indexed by `J` if and only if
`P = L` or `ζ` is injective. -/]
theorem forall_exists_mul_inv_comp_mem_iff {L I J : Type*} [Group L] {P : Subgroup L} {ζ : I → J} :
    (∀ g : I → L, ∃ l : J → L, ∀ i, g i * (l (ζ i))⁻¹ ∈ P) ↔ P = ⊤ ∨ Function.Injective ζ := by
  classical
  constructor
  · refine fun h ↦ or_iff_not_imp_right.mpr fun hinj ↦ (eq_top_iff' P).mpr fun x ↦ ?_
    obtain ⟨i, i', hi, hne⟩ := Function.not_injective_iff.mp hinj
    obtain ⟨l, hl⟩ := h (Pi.mulSingle i x)
    have h₁ := hl i
    have h₂ := hl i'
    rw [Pi.mulSingle_eq_same] at h₁
    rw [Pi.mulSingle_eq_of_ne hne.symm, one_mul, ← hi] at h₂
    exact (P.mul_mem_cancel_right h₂).mp h₁
  · rintro (rfl | hinj) g
    · exact ⟨1, fun i ↦ mem_top _⟩
    · exact ⟨Function.extend ζ g 1, fun i ↦ by simp [hinj.extend_apply]⟩

/-- Adjoining `z` to the inverse image of a product of subgroups enlarges only `H i` if
`ρ z j` belongs to `H j` at every index `j ≠ i` and `ρ z i` normalizes `H i`.
No surjectivity of `ρ` is needed. -/
theorem comap_pi_sup_zpowers {G I : Type*} [Group G] [DecidableEq I]
    {A : I → Type*} [∀ j, Group (A j)] (H : ∀ j, Subgroup (A j))
    (ρ : G →* ∀ j, A j) (i : I) (z : G)
    (haway : ∀ j ≠ i, ρ z j ∈ H j) (hn : ρ z i ∈ normalizer (H i : Set (A i))) :
    (pi Set.univ H).comap ρ ⊔ zpowers z =
      (pi Set.univ (Function.update H i (H i ⊔ zpowers (ρ z i)))).comap ρ := by
  refine le_antisymm (sup_le ?_ (zpowers_le.mpr ?_)) ?_
  · have h : H ≤ Function.update H i (H i ⊔ zpowers (ρ z i)) :=
      le_update_self_iff.mpr le_sup_left
    exact comap_mono (Set.pi_mono (fun j _ ↦ h j))
  · rw [mem_comap, mem_pi]
    intro j _
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      exact mem_sup_right (mem_zpowers _)
    · simpa only [Function.update_of_ne hji] using haway j hji
  intro g hg
  rw [mem_comap, mem_pi] at hg
  have hi := hg i (Set.mem_univ i)
  rw [Function.update_self] at hi
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (mem_sup_of_right_le_normalizer_left (zpowers_le.mpr hn)).mp hi
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hb
  have hfix : g * z ^ (-k) ∈ (pi Set.univ H).comap ρ := by
    rw [mem_comap, mem_pi]
    intro j _
    have hmul : ρ (g * z ^ (-k)) j = ρ g j * (ρ z j) ^ (-k) := by simp
    rw [hmul]
    rcases eq_or_ne j i with rfl | hji
    · simpa [← hab, mul_assoc, ← zpow_add] using ha
    · have hj : ρ g j ∈ H j := by
        simpa only [Function.update_of_ne hji] using hg j (Set.mem_univ j)
      exact mul_mem hj (zpow_mem (haway j hji) _)
  have hproduct := mul_mem_sup hfix (zpow_mem_zpowers z k)
  simpa [mul_assoc, ← zpow_add] using hproduct

end Subgroup

/-- The unit vectors generate the additive group of integer vectors with finitely many entries: an
additive subgroup that contains all `Pi.single i 1` contains every vector. -/
theorem _root_.AddSubgroup.mem_of_single_one_mem {ι : Type*} [Finite ι] [DecidableEq ι]
    (H : AddSubgroup (ι → ℤ)) (h : ∀ i, Pi.single i 1 ∈ H) (a : ι → ℤ) : a ∈ H :=
  H.pi_mem_of_single_mem a fun i ↦ by
    have := zsmul_mem (h i) (a i)
    rwa [← Pi.single_zsmul, smul_eq_mul, mul_one] at this

namespace MonoidHom

variable {η : Type*} {f g : η → Type*} [∀ i, Group (f i)] [∀ i, Group (g i)]

/-- The kernel of a product of homomorphisms is the product of their kernels. -/
@[to_additive (attr := simp) /-- The kernel of a product of additive homomorphisms is the product
of their kernels. -/]
theorem ker_piMap (φ : ∀ i, f i →* g i) :
    (piMap φ).ker = Subgroup.pi Set.univ fun i ↦ (φ i).ker := by
  ext x
  simp [Subgroup.mem_pi, funext_iff]

/-- The range of a product of homomorphisms is the product of their ranges. -/
@[to_additive (attr := simp) /-- The range of a product of additive homomorphisms is the product
of their ranges. -/]
theorem range_piMap (φ : ∀ i, f i →* g i) :
    (piMap φ).range = Subgroup.pi Set.univ fun i ↦ (φ i).range := by
  simp_rw [range_eq_map, ← Subgroup.map_piMap_pi, Subgroup.pi_top]

end MonoidHom

namespace TauCeti

/-- Under `Subgroup.piEquiv K`, restriction of `Subgroup.pi s H` to the product of the `K i`
is the product of the coordinatewise restrictions of `H i` to `K i` on `s`. -/
@[to_additive
/-- Under `AddSubgroup.piEquiv K`, restriction of `AddSubgroup.pi s H` to the product of the `K i`
is the product of the coordinatewise restrictions of `H i` to `K i` on `s`. -/]
theorem subgroup_pi_subgroupOf_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (s : Set ι) (H K : ∀ i, Subgroup (G i)) :
    (Subgroup.pi s H).subgroupOf (Subgroup.pi Set.univ K) =
      (Subgroup.pi s fun i ↦ (H i).subgroupOf (K i)).comap (Subgroup.piEquiv K).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_pi,
    MulEquiv.coe_toMonoidHom, Subgroup.coe_piEquiv_apply]

end TauCeti

namespace Set

/-- If `H i = ⊤` for all `i ∉ I`, then `Subgroup.pi Set.univ H = Subgroup.pi I H`. -/
@[to_additive
/-- If `H i = ⊤` for all `i ∉ I`, then `AddSubgroup.pi Set.univ H = AddSubgroup.pi I H`. -/]
theorem subgroup_pi_univ_eq_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (I : Set ι) (H : ∀ i, Subgroup (G i)) (hH : ∀ i ∉ I, H i = ⊤) :
    Subgroup.pi Set.univ H = Subgroup.pi I H := by
  ext x
  simp only [Subgroup.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ I
  · exact h i hi
  · rw [hH i hi]
    exact Subgroup.mem_top _

end Set

namespace Subgroup.Normal

open scoped commutatorElement

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- In a normal subgroup of a product, commutators of a coordinate projection with the entire
factor lift to elements supported just on that coordinate. -/
theorem commutator_map_eval_le_comap_mulSingle [DecidableEq ι]
    (H : Subgroup (∀ i, G i)) [H.Normal] (i : ι) :
    ⁅H.map (Pi.evalMonoidHom G i), (⊤ : Subgroup (G i))⁆ ≤ H.comap (MonoidHom.mulSingle G i) := by
  apply commutator_le.mpr
  rintro _ ⟨g, hg, rfl⟩ x _
  have hx : Pi.mulSingle i x ∈ (⊤ : Subgroup (∀ j, G j)) := Subgroup.mem_top _
  have hmem := commutator_le_left H ⊤ (commutator_mem_commutator hg hx)
  rw [Subgroup.mem_comap, MonoidHom.mulSingle_apply, Pi.evalMonoidHom_apply]
  convert hmem using 1
  ext j
  by_cases hj : j = i
  · subst j
    simp [commutatorElement_def]
  · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne hj]

end Subgroup.Normal
