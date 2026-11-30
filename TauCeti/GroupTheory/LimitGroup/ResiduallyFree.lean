/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.BigPowers
public import TauCeti.GroupTheory.FreeGroup.CSA
public import TauCeti.GroupTheory.FreeGroup.Discrimination
public import TauCeti.GroupTheory.GroupAlgGeom.Discrimination
public import TauCeti.GroupTheory.GroupAlgGeom.Domain
public import TauCeti.GroupTheory.MalcevEquation
import TauCeti.GroupTheory.FreeGroup.MaximalExponent
import TauCeti.GroupTheory.FreeGroup.Vaught

/-!
# Residually free and fully residually free groups

A group `G` is *residually free* when every nonidentity element survives under some homomorphism
from `G` to a free group, and *fully residually free* (freely discriminated, `ω`-residually free)
when every finite family of nonidentity elements survives simultaneously under one such
homomorphism. By a theorem of Sela and of Champetier and Guirardel, the finitely generated fully
residually free groups are exactly the limit groups; this file develops only the definitions and
their elementary properties.

The free target in the definitions is a `FreeGroup ι` with `ι` in the universe of `G`. By
`FreeGroup.exists_monoidHom_fin_two_forall_ne_one` the free group of rank two always suffices, so
both properties are separation, respectively discrimination, by `FreeGroup (Fin 2)` with trivial
coefficients in the sense of `TauCeti.GroupAlgGeom`. This makes both properties independent of
universes and gives their inheritance by subgroups.

Free groups are fully residually free, and residually free groups have unique roots, hence are
torsion-free; in particular a nontrivial finite group is not residually free. Residually free
groups satisfy Vaught's condition: if `x ^ 2 * y ^ 2 * z ^ 2 = 1` and two of `x`, `y`, `z` did not
commute, their commutator would survive in a free group where the equation holds, contradicting
Lyndon's theorem there (`IsFreeGroup.isVaught`). Every nonidentity
element of a residually free group is a positive power of an element that is not a proper power,
because its root exponents are bounded by those of a nonidentity image in a free group. With unique
roots, that root has the same centralizer as the element (`Subgroup.centralizer_pow_eq`), so an
extension of the centralizer of a nonidentity element is also one of a non-proper-power. In
particular a nonabelian residually free group has an element that is not a proper power and does
not lie in the center.
Fully residually free groups are CSA, hence commutative transitive with abelian centralizers of
nonidentity elements: one homomorphism to a free group can keep any two nonidentity elements
nontrivial, and the CSA property is witnessed by pairs of elements. Consequently a nonabelian
fully residually free group is a domain in the sense of algebraic geometry over groups.
Every power `ℤ^ι` of the infinite cyclic group, in particular the free abelian group `ℤⁿ`, is
discriminated by `ℤ` with trivial coefficients, since it is separated by its coordinate
projections and `ℤ` is torsion-free abelian (`TauCeti.GroupAlgGeom.isDiscriminatedBy_pi`), hence
fully residually free.
Residual freeness passes to arbitrary products, so `FreeGroup (Fin 2) × Multiplicative ℤ` is
residually free; like every product of a nonabelian group and a nontrivial group it is not
commutative transitive, hence not fully residually free. Thus the two notions differ. For the
same reason `FreeGroup (Fin 2) × FreeGroup (Fin 2)`, a product of two fully residually free
groups, is residually free but not fully residually free. Fully residually free groups also
inherit the big powers property from free groups, since one homomorphism to a free group can keep
every entry of a tuple and every commutator of consecutive entries nontrivial.

## Main definitions

* `TauCeti.LimitGroup.IsResiduallyFree`: residually free groups.
* `TauCeti.LimitGroup.IsFullyResiduallyFree`: fully residually free groups.

## Main results

* `TauCeti.LimitGroup.isFullyResiduallyFree_iff_isDiscriminatedBy`: full residual freeness is
  discrimination by `FreeGroup (Fin 2)` with trivial coefficients.
* `TauCeti.LimitGroup.IsFullyResiduallyFree.of_injective`: subgroups of fully residually free
  groups are fully residually free.
* `TauCeti.LimitGroup.IsFullyResiduallyFree.of_isDiscriminatedBy`: a group discriminated by a fully
  residually free group is fully residually free.
* `TauCeti.LimitGroup.IsResiduallyFree.pi`: products of residually free groups are residually
  free.
* `TauCeti.LimitGroup.IsResiduallyFree.hasUniqueRoots`: residually free groups have unique roots.
* `TauCeti.LimitGroup.IsResiduallyFree.isMulTorsionFree`: residually free groups are
  torsion-free.
* `TauCeti.LimitGroup.IsResiduallyFree.isVaught`: residually free groups satisfy Vaught's
  condition.
* `TauCeti.LimitGroup.IsResiduallyFree.exists_maximalRoot`: in a residually free group every
  nonidentity element is `r ^ k` with `k ≠ 0`, `r` not a proper power, and `k` the greatest root
  exponent of the element.
* `TauCeti.LimitGroup.IsResiduallyFree.centralizerExt_root_reduction`: in a residually free group
  every nonidentity element `u` is `r ^ d` with `d ≠ 0`, `r` not a proper power, and
  `C_G(u) = C_G(r)`.
* `TauCeti.LimitGroup.IsResiduallyFree.exists_not_isProperPower_notMem_centralizer`: a nonabelian
  residually free group has an element `u` that is not a proper power and an element outside
  `C_G(u)`.
* `TauCeti.LimitGroup.IsFullyResiduallyFree.isCSA`: fully residually free groups are CSA.
* `TauCeti.LimitGroup.IsFullyResiduallyFree.isCommTransitive`: fully residually free groups are
  commutative transitive.
* `TauCeti.LimitGroup.IsFullyResiduallyFree.isGDomain_id`: nonabelian fully residually free
  groups are domains.
* `TauCeti.LimitGroup.IsFullyResiduallyFree.isBP`: fully residually free groups have the big
  powers property.
* `TauCeti.LimitGroup.isFullyResiduallyFree_multiplicative_pi_int`: every power `ℤ^ι` of `ℤ`, in
  particular `ℤⁿ`, is fully residually free.
* `TauCeti.LimitGroup.not_isFullyResiduallyFree_freeGroup_prod_int`: `F₂ × ℤ` is residually free
  but not fully residually free.
* `TauCeti.LimitGroup.not_isFullyResiduallyFree_freeGroup_prod_freeGroup`: `F₂ × F₂` is
  residually free but not fully residually free.

## References

* C. Champetier, V. Guirardel, *Limit groups as limits of free groups*, Israel J. Math. 146
  (2005), §2.3 (Definition 2.5) and Proposition 3.1.
* O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
  (2005), §2.6 and §3.1 (Lemma 2).
* R. C. Lyndon, *The equation `a²b² = c²` in free groups*, Michigan Math. J. 6 (1959).
* G. Baumslag, A. Myasnikov, V. Remeslennikov, *Algebraic geometry over groups I. Algebraic sets
  and ideal theory*, J. Algebra 219 (1999), §2.1.
-/

public section

open Group
open scoped commutatorElement

universe u v

namespace TauCeti.LimitGroup

open GroupAlgGeom

variable {G : Type u} [Group G] {H : Type v} [Group H]

variable (G) in
/-- A group is *residually free* when every nonidentity element survives under some homomorphism
to a free group `FreeGroup ι`, with `ι` in the universe of the group. -/
def IsResiduallyFree : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (ι : Type u) (φ : G →* FreeGroup ι), φ g ≠ 1

variable (G) in
/-- A group is *fully residually free* when every finite family of nonidentity elements survives
simultaneously under one homomorphism to a free group `FreeGroup ι`, with `ι` in the universe of
the group. -/
def IsFullyResiduallyFree : Prop :=
  ∀ s : Finset G, (∀ g ∈ s, g ≠ 1) → ∃ (ι : Type u) (φ : G →* FreeGroup ι), ∀ g ∈ s, φ g ≠ 1

/-- Characterization of residual freeness by homomorphisms to free groups `FreeGroup ι`, with `ι`
in the universe of the group. -/
theorem isResiduallyFree_def :
    IsResiduallyFree G ↔ ∀ g : G, g ≠ 1 → ∃ (ι : Type u) (φ : G →* FreeGroup ι), φ g ≠ 1 :=
  Iff.rfl

/-- Characterization of full residual freeness by homomorphisms to free groups `FreeGroup ι`, with
`ι` in the universe of the group. -/
theorem isFullyResiduallyFree_def :
    IsFullyResiduallyFree G ↔
      ∀ s : Finset G, (∀ g ∈ s, g ≠ 1) →
        ∃ (ι : Type u) (φ : G →* FreeGroup ι), ∀ g ∈ s, φ g ≠ 1 :=
  Iff.rfl

/-- A group is fully residually free if and only if every finite family of nonidentity elements
survives under one homomorphism to the free group of rank two. -/
theorem isFullyResiduallyFree_iff_fin_two :
    IsFullyResiduallyFree G ↔
      ∀ s : Finset G, (∀ g ∈ s, g ≠ 1) → ∃ φ : G →* FreeGroup (Fin 2), ∀ g ∈ s, φ g ≠ 1 := by
  classical
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · obtain ⟨ι, φ, hφ⟩ := h s hs
    obtain ⟨ψ, hψ⟩ := FreeGroup.exists_monoidHom_fin_two_forall_ne_one (s.image φ)
      (by simpa using hφ)
    exact ⟨ψ.comp φ, fun g hg => hψ (φ g) (Finset.mem_image_of_mem φ hg)⟩
  · obtain ⟨φ, hφ⟩ := h s hs
    let e := FreeGroup.freeGroupCongr (Equiv.ulift.{u}.symm : Fin 2 ≃ ULift.{u} (Fin 2))
    exact ⟨ULift.{u} (Fin 2), e.toMonoidHom.comp φ, fun g hg => by simpa using hφ g hg⟩

/-- A group is residually free if and only if every nonidentity element survives under some
homomorphism to the free group of rank two. -/
theorem isResiduallyFree_iff_fin_two :
    IsResiduallyFree G ↔ ∀ g : G, g ≠ 1 → ∃ φ : G →* FreeGroup (Fin 2), φ g ≠ 1 := by
  classical
  refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · obtain ⟨ι, φ, hφ⟩ := h g hg
    obtain ⟨ψ, hψ⟩ := FreeGroup.exists_monoidHom_fin_two_forall_ne_one {φ g} (by simpa using hφ)
    exact ⟨ψ.comp φ, hψ (φ g) (Finset.mem_singleton_self _)⟩
  · obtain ⟨φ, hφ⟩ := h g hg
    let e := FreeGroup.freeGroupCongr (Equiv.ulift.{u}.symm : Fin 2 ≃ ULift.{u} (Fin 2))
    exact ⟨ULift.{u} (Fin 2), e.toMonoidHom.comp φ, by simpa using hφ⟩

/-- Full residual freeness is discrimination by the free group of rank two, with trivial
coefficients. -/
theorem isFullyResiduallyFree_iff_isDiscriminatedBy :
    IsFullyResiduallyFree G ↔
      IsDiscriminatedBy (1 : Unit →* G) (1 : Unit →* FreeGroup (Fin 2)) := by
  rw [isFullyResiduallyFree_iff_fin_two, isDiscriminatedBy_def]
  exact forall₂_congr fun s _ =>
    ⟨fun ⟨φ, hφ⟩ => ⟨⟨φ, fun _ => by simp⟩, hφ⟩, fun ⟨φ, hφ⟩ => ⟨φ, hφ⟩⟩

/-- Residual freeness is separation by the free group of rank two, with trivial coefficients. -/
theorem isResiduallyFree_iff_isSeparatedBy :
    IsResiduallyFree G ↔ IsSeparatedBy (1 : Unit →* G) (1 : Unit →* FreeGroup (Fin 2)) := by
  rw [isResiduallyFree_iff_fin_two, isSeparatedBy_def]
  exact forall₂_congr fun g _ =>
    ⟨fun ⟨φ, hφ⟩ => ⟨⟨φ, fun _ => by simp⟩, hφ⟩, fun ⟨φ, hφ⟩ => ⟨φ, hφ⟩⟩

/-- A fully residually free group is residually free. -/
theorem IsFullyResiduallyFree.isResiduallyFree (h : IsFullyResiduallyFree G) :
    IsResiduallyFree G :=
  isResiduallyFree_iff_isSeparatedBy.2
    (isFullyResiduallyFree_iff_isDiscriminatedBy.1 h).isSeparatedBy

/-- A group with an injective homomorphism to a residually free group is residually free. In
particular subgroups of residually free groups are residually free. -/
theorem IsResiduallyFree.of_injective (h : IsResiduallyFree G) {f : H →* G}
    (hf : Function.Injective f) : IsResiduallyFree H :=
  isResiduallyFree_iff_isSeparatedBy.2 <|
    (isResiduallyFree_iff_isSeparatedBy.1 h).of_injective ⟨f, fun _ => by simp⟩ hf

/-- A group with an injective homomorphism to a fully residually free group is fully residually
free. In particular subgroups of fully residually free groups are fully residually free. -/
theorem IsFullyResiduallyFree.of_injective (h : IsFullyResiduallyFree G) {f : H →* G}
    (hf : Function.Injective f) : IsFullyResiduallyFree H :=
  isFullyResiduallyFree_iff_isDiscriminatedBy.2 <|
    (isFullyResiduallyFree_iff_isDiscriminatedBy.1 h).of_injective ⟨f, fun _ => by simp⟩ hf

/-- A group separated by a residually free group, relative to any coefficient group, is residually
free. -/
theorem IsResiduallyFree.of_isSeparatedBy (h : IsResiduallyFree G) {C K : Type*} [Group C]
    [Group K] {ιK : C →* K} {ιG : C →* G} (hK : IsSeparatedBy ιK ιG) : IsResiduallyFree K := by
  have hK' := hK.comp (1 : Unit →* C)
  rw [MonoidHom.comp_one, MonoidHom.comp_one] at hK'
  exact isResiduallyFree_iff_isSeparatedBy.2 (hK'.trans (isResiduallyFree_iff_isSeparatedBy.1 h))

/-- A group discriminated by a fully residually free group, relative to any coefficient group, is
fully residually free. -/
theorem IsFullyResiduallyFree.of_isDiscriminatedBy (h : IsFullyResiduallyFree G) {C K : Type*}
    [Group C] [Group K] {ιK : C →* K} {ιG : C →* G} (hK : IsDiscriminatedBy ιK ιG) :
    IsFullyResiduallyFree K := by
  have hK' := hK.comp (1 : Unit →* C)
  rw [MonoidHom.comp_one, MonoidHom.comp_one] at hK'
  exact isFullyResiduallyFree_iff_isDiscriminatedBy.2
    (hK'.trans (isFullyResiduallyFree_iff_isDiscriminatedBy.1 h))

/-- A free group is fully residually free. -/
theorem isFullyResiduallyFree_of_isFreeGroup [IsFreeGroup G] : IsFullyResiduallyFree G :=
  fun s hs => ⟨IsFreeGroup.Generators G, (IsFreeGroup.toFreeGroup G).toMonoidHom,
    fun g hg => by simpa using hs g hg⟩

/-- A trivial group is fully residually free: there are no nonidentity elements to keep. -/
theorem isFullyResiduallyFree_of_subsingleton [Subsingleton G] : IsFullyResiduallyFree G :=
  fun _ hs => ⟨PEmpty, 1, fun g hg => (hs g hg (Subsingleton.elim g 1)).elim⟩

/-- A product of residually free groups is residually free, through the two projections. -/
theorem IsResiduallyFree.prod (hG : IsResiduallyFree G) (hH : IsResiduallyFree H) :
    IsResiduallyFree (G × H) := by
  rw [isResiduallyFree_iff_fin_two] at hG hH ⊢
  rintro ⟨g, h⟩ hgh
  by_cases hg : g = 1
  · obtain ⟨φ, hφ⟩ := hH h fun hh => hgh (by simp [hg, hh])
    exact ⟨φ.comp (MonoidHom.snd G H), hφ⟩
  · obtain ⟨φ, hφ⟩ := hG g hg
    exact ⟨φ.comp (MonoidHom.fst G H), hφ⟩

/-- A product of any family of residually free groups is residually free, through the
projections. -/
theorem IsResiduallyFree.pi {κ : Type*} {K : κ → Type*} [∀ i, Group (K i)]
    (h : ∀ i, IsResiduallyFree (K i)) : IsResiduallyFree (∀ i, K i) := by
  rw [isResiduallyFree_iff_fin_two]
  intro g hg
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
  obtain ⟨φ, hφ⟩ := isResiduallyFree_iff_fin_two.1 (h i) (g i) hi
  exact ⟨φ.comp (Pi.evalMonoidHom K i), hφ⟩

/-- A residually free group has unique roots: if `x ^ n = y ^ n` with `n ≠ 0` and `x ≠ y`, then
`x * y⁻¹ ≠ 1` survives in some free group, where roots are unique. -/
theorem IsResiduallyFree.hasUniqueRoots (h : IsResiduallyFree G) : HasUniqueRoots G where
  pow_left_injective n hn x y hxy := by
    by_contra hne
    obtain ⟨ι, φ, hφ⟩ := h (x * y⁻¹) (mul_inv_eq_one.not.mpr hne)
    refine hφ ((map_mul_inv φ x y).trans (mul_inv_eq_one.mpr (pow_left_injective hn ?_)))
    simpa only [map_pow] using congrArg φ hxy

/-- A residually free group is torsion-free, since it has unique roots. -/
theorem IsResiduallyFree.isMulTorsionFree (h : IsResiduallyFree G) : IsMulTorsionFree G :=
  have := h.hasUniqueRoots
  inferInstance

/-- A residually free group satisfies Vaught's condition: `x ^ 2 * y ^ 2 * z ^ 2 = 1` forces `x`,
`y` and `z` to commute pairwise. For a fully residually free group, apply it to
`IsFullyResiduallyFree.isResiduallyFree`. -/
theorem IsResiduallyFree.isVaught (h : IsResiduallyFree G) : IsVaught G := by
  refine (isVaught_iff G).2 fun x y z hxyz => ?_
  -- Two elements whose images commute in every free group commute: otherwise their commutator
  -- would survive in some free group.
  have key {a b : G} (hab : ∀ (ι : Type u) (φ : G →* FreeGroup ι), Commute (φ a) (φ b)) :
      Commute a b := by
    by_contra hne
    obtain ⟨ι, φ, hφ⟩ := h ⁅a, b⁆ (mt commutatorElement_eq_one_iff_commute.1 hne)
    simp [map_commutatorElement, commutatorElement_eq_one_iff_commute, hab ι φ] at hφ
  -- The images of `x`, `y`, `z` in a free group commute pairwise by Lyndon's theorem.
  have hφ (ι : Type u) (φ : G →* FreeGroup ι) :=
    (isVaught_iff _).1 IsFreeGroup.isVaught (φ x) (φ y) (φ z) (by simpa using congrArg φ hxyz)
  exact ⟨key fun ι φ => (hφ ι φ).1, key fun ι φ => (hφ ι φ).2.1, key fun ι φ => (hφ ι φ).2.2⟩

/-- Every nonidentity element `u` of a residually free group is `r ^ k` for some `k ≠ 0` and some
`r` that is not a proper power, with `k` the greatest exponent of a root of `u`: root exponents of
`u` are bounded by the reduced-word length of a nonidentity image of `u` in a free group. -/
theorem IsResiduallyFree.exists_maximalRoot (h : IsResiduallyFree G) {u : G} (hu : u ≠ 1) :
    ∃ (r : G) (k : ℕ), k ≠ 0 ∧ r ^ k = u ∧ ¬IsProperPower r ∧
      ∀ (y : G) (n : ℕ), y ^ n = u → n ≤ k := by
  refine exists_maximalRoot_of_bddAbove ?_
  obtain ⟨ι, φ, hφ⟩ := h u hu
  classical
  exact ⟨FreeGroup.norm (φ u), fun n ⟨y, hy⟩ =>
    FreeGroup.le_norm_of_pow_eq (y := φ y) hφ (by rw [← map_pow, hy])⟩

/-- Root reduction for extensions of centralizers: every nonidentity element `u` of a residually
free group is `r ^ d` for some `d ≠ 0` and some `r` that is not a proper power with
`C_G(u) = C_G(r)`. Hence an extension of the centralizer of `u` is one of the centralizer of `r`
(`CentralizerExt.congr`), an admissible step when the rank is positive. -/
theorem IsResiduallyFree.centralizerExt_root_reduction (h : IsResiduallyFree G) {u : G}
    (hu : u ≠ 1) :
    ∃ (r : G) (d : ℕ), d ≠ 0 ∧ r ^ d = u ∧ ¬IsProperPower r ∧
      Subgroup.centralizer {u} = Subgroup.centralizer {r} := by
  obtain ⟨r, d, hd, rfl, hr, -⟩ := h.exists_maximalRoot hu
  have := h.hasUniqueRoots
  exact ⟨r, d, hd, rfl, hr, Subgroup.centralizer_pow_eq r hd⟩

/-- A nonabelian residually free group has an element `u` that is not a proper power and an
element `g` outside `C_G(u)`. -/
theorem IsResiduallyFree.exists_not_isProperPower_notMem_centralizer (h : IsResiduallyFree G)
    (hG : ¬IsMulCommutative G) : ∃ u g : G, ¬IsProperPower u ∧ g ∉ Subgroup.centralizer {u} := by
  obtain ⟨a, b, hab⟩ : ∃ a b : G, b * a ≠ a * b := by
    by_contra! hcomm
    exact hG ⟨⟨fun a b => hcomm b a⟩⟩
  -- Root reduction replaces `a` by a root `r` that is not a proper power, with `C_G(a) = C_G(r)`.
  obtain ⟨r, -, -, -, hr, hC⟩ := h.centralizerExt_root_reduction (u := a)
    (by rintro rfl; simp at hab)
  exact ⟨r, b, hr, by rwa [← hC, Subgroup.mem_centralizer_singleton_iff]⟩

/-- A nontrivial finite group, such as `ℤ/2`, is not residually free. -/
theorem not_isResiduallyFree_of_finite [Finite G] [Nontrivial G] : ¬IsResiduallyFree G := by
  intro h
  have := h.isMulTorsionFree
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact not_isOfFinOrder_of_isMulTorsionFree hg (isOfFinOrder_of_finite g)

/-- A fully residually free group is CSA: its maximal abelian subgroups are malnormal. -/
theorem IsFullyResiduallyFree.isCSA (h : IsFullyResiduallyFree G) : IsCSA G := by
  classical
  refine IsFreeGroup.isCSA.of_forall_exists_monoidHom (H := FreeGroup (Fin 2))
    fun a b ha hb => ?_
  obtain ⟨φ, hφ⟩ := isFullyResiduallyFree_iff_fin_two.1 h {a, b} (by simp [ha, hb])
  exact ⟨φ, hφ a (by simp), hφ b (by simp)⟩

/-- A fully residually free group is commutative transitive: if `y ≠ 1`, `Commute x y`, and
`Commute y z`, then `Commute x z`. -/
theorem IsFullyResiduallyFree.isCommTransitive (h : IsFullyResiduallyFree G) :
    IsCommTransitive G :=
  h.isCSA.isCommTransitive

/-- A nonabelian fully residually free group is a domain: for any two nonidentity elements `x`
and `y`, some conjugate of `y` does not commute with `x`. -/
theorem IsFullyResiduallyFree.isGDomain_id (h : IsFullyResiduallyFree G)
    (hG : ¬IsMulCommutative G) : IsGDomain (MonoidHom.id G) :=
  IsGDomain.of_isCSA_of_injective h.isCSA Function.injective_id hG

/-- A fully residually free group has the big powers property, inherited from the free group of
rank two through one homomorphism keeping the entries of a tuple and the commutators of
consecutive entries nontrivial. -/
theorem IsFullyResiduallyFree.isBP (h : IsFullyResiduallyFree G) : IsBP G :=
  FreeGroup.isBP.of_forall_finset_exists_monoidHom (isFullyResiduallyFree_iff_fin_two.1 h)

/-- The infinite cyclic group `ℤ` is fully residually free: it is the free group of rank one. -/
theorem isFullyResiduallyFree_multiplicative_int : IsFullyResiduallyFree (Multiplicative ℤ) :=
  (isFullyResiduallyFree_of_isFreeGroup (G := FreeGroup Unit)).of_injective
    (f := FreeGroup.mulEquivIntOfUnique.symm.toMonoidHom)
    FreeGroup.mulEquivIntOfUnique.symm.injective

/-- Every power `ℤ^ι` of the infinite cyclic group, in particular the free abelian group `ℤⁿ` of
rank `n`, is fully residually free. -/
theorem isFullyResiduallyFree_multiplicative_pi_int (ι : Type*) :
    IsFullyResiduallyFree (Multiplicative (ι → ℤ)) :=
  (isFullyResiduallyFree_multiplicative_int.of_isDiscriminatedBy
    (isDiscriminatedBy_pi ι)).of_injective (f := (MulEquiv.funMultiplicative ι ℤ).toMonoidHom)
    (MulEquiv.funMultiplicative ι ℤ).injective

/-- The product of a nonabelian group and a nontrivial group is not fully residually free, since
it is not commutative transitive. -/
theorem not_isFullyResiduallyFree_prod_of_nontrivial [Nontrivial H] (hG : ¬IsMulCommutative G) :
    ¬IsFullyResiduallyFree (G × H) := fun h =>
  not_isCommTransitive_prod_of_nontrivial hG h.isCommTransitive

/-- `F₂ × ℤ` is residually free, through its projections to the factors. -/
theorem isResiduallyFree_freeGroup_prod_int :
    IsResiduallyFree (FreeGroup (Fin 2) × Multiplicative ℤ) :=
  isFullyResiduallyFree_of_isFreeGroup.isResiduallyFree.prod
    isFullyResiduallyFree_multiplicative_int.isResiduallyFree

/-- `F₂ × ℤ` is not fully residually free, since it is not commutative transitive. Together with
`isResiduallyFree_freeGroup_prod_int` this separates the two notions. -/
theorem not_isFullyResiduallyFree_freeGroup_prod_int :
    ¬IsFullyResiduallyFree (FreeGroup (Fin 2) × Multiplicative ℤ) :=
  not_isFullyResiduallyFree_prod_of_nontrivial fun hcomm =>
    not_subsingleton (Fin 2) (FreeGroup.isMulCommutative_iff_subsingleton.mp hcomm)

/-- `F₂ × F₂` is residually free, through its projections to the factors. -/
theorem isResiduallyFree_freeGroup_prod_freeGroup :
    IsResiduallyFree (FreeGroup (Fin 2) × FreeGroup (Fin 2)) :=
  isFullyResiduallyFree_of_isFreeGroup.isResiduallyFree.prod
    isFullyResiduallyFree_of_isFreeGroup.isResiduallyFree

/-- `F₂ × F₂` is not fully residually free, although both factors are: a product of two fully
residually free groups need not be fully residually free. -/
theorem not_isFullyResiduallyFree_freeGroup_prod_freeGroup :
    ¬IsFullyResiduallyFree (FreeGroup (Fin 2) × FreeGroup (Fin 2)) :=
  not_isFullyResiduallyFree_prod_of_nontrivial fun hcomm =>
    not_subsingleton (Fin 2) (FreeGroup.isMulCommutative_iff_subsingleton.mp hcomm)

end TauCeti.LimitGroup
