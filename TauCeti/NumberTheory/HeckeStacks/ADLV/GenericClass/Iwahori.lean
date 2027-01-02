/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
public import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.GenericNewtonPoint
import TauCeti.NumberTheory.HeckeStacks.ADLV.DeligneLusztigReduction
import TauCeti.NumberTheory.HeckeStacks.ADLV.Terminal
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.IwahoriWeyl
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The generic class of an Iwahori double coset of `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_(n+1)(L)`, the matrices over
`O` that are upper triangular modulo `π`. An element `w` of the Iwahori–Weyl group
`ℤ ^ (n + 1) ⋊ S_(n+1)` has a monomial lift `m_w` for the uniformizer `π`
(`TauCeti.GeneralLinear.iwahoriWeylLift`).

This file proves that the generic class `[b_w]` (`TauCeti.ADLV.IsGenericClass`) exists for every
`w`: among the `σ`-conjugacy classes which meet `I m_w I` there is a greatest one in the Newton
order. It is the class of `m_x` for an element `x ≤ w` in the Bruhat order whose dominant Newton
point is the greatest one among the elements below `w`. In particular, all classes which meet
`I m_y I` for some `y ≤ w` lie below `[b_w]`: the generic class does not change if one replaces the
double coset by its closure, the union of the `I m_y I` with `y ≤ w`.

The Deligne–Lusztig reduction shows that the classes which meet `I m_w I` are the classes of the
`m_x`, where `x` runs through the ends of the reduction paths that start at `w`. Every such class is
also the class of `m_x` for an element `x ≤ w`. On the other hand the greatest Newton point below
`w` is attained at the end of a reduction path.

## Main results

* `TauCeti.ADLV.mem_occurringClasses_iwahoriWeylLift_iff_exists_hasReductionPath`: the classes which
  occur for `w` are those of the ends of the reduction paths from `w`.
* `TauCeti.ADLV.exists_iwahoriWeylBruhatLE_mk_eq_of_mem_occurringClasses`: every class which occurs
  for `w` is the class of the lift of an element `x ≤ w`.
* `TauCeti.ADLV.isGenericClass_mk_iwahoriWeylLift_of_hasReductionPath`: a reduction path from `w` to
  a terminal element `x` in which no step lowers the length by two ends in the generic class.
* `TauCeti.ADLV.exists_isGenericClass_iwahoriWeylLift`: **the generic class exists**. There are
  versions for the fraction field of the Witt vectors of an algebraically closed field
  (`TauCeti.ADLV.exists_isGenericClass_iwahoriWeylLift_wittVector`), and for the completion
  `Breve E` of the maximal unramified extension of a nonarchimedean local field `E`
  (`TauCeti.ADLV.exists_isGenericClass_iwahoriWeylLift_breve`).
* `TauCeti.ADLV.IsGenericClass.newtonLE_of_iwahoriWeylBruhatLE`: the classes which occur for the
  elements `x ≤ w` lie below the generic class of `w`.
* `TauCeti.ADLV.isGenericClass_mk_iwahoriWeylLift_iff`: for `x ≤ w`, the class of the lift of `x` is
  the generic class of `w` if and only if the dominant Newton point of `x` is the greatest one among
  the elements below `w`.

## References

* E. Viehmann, *Truncations of level 1 of elements in the loop group of a reductive group*, Ann. of
  Math. 179 (2014), 1009–1040, Corollary 5.6.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §4.
* E. Milićević and E. Viehmann, *Generic Newton points and the Newton poset in Iwahori-double
  cosets*, Forum Math. Sigma 8 (2020), e50.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §4.1.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom RootPairing TauCeti.GeneralLinear
open scoped WithZero

namespace TauCeti.ADLV

universe v

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {u : Lˣ} (hu : (u : L) = algebraMap O L π)
  {n : ℕ} [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {w x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  {c d : (GeneralLinearGroup.map (n := Fin (n + 1)) σ).TwistedConjClasses}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

include hσ hf hφ hπ hφπ hu

/-- **The occurring classes are the ends of the reduction paths.** A `σ`-conjugacy class occurs for
`w` if and only if it is the class of the lift of an element `x` for which there is a reduction path
from `w` to `x`. -/
theorem mem_occurringClasses_iwahoriWeylLift_iff_exists_hasReductionPath :
    c ∈ occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u w) ↔
      ∃ m x, (MonoidHom.id _).HasReductionPath (diagonalRootBase n).iwahoriWeylLength
          (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
            ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s)) m
          (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
          (diagonalExtendedAffineWeylGroupMulEquiv _ x) ∧
        TwistedConjClasses.mk _ (iwahoriWeylLift u x) = c := by
  have hσu : σ u = u := by rw [hu, hσ, hφπ]
  have hI : (I).map (GeneralLinearGroup.map σ) = I := map_map_algebraMap_iwahori_of_surjective hσ
    (IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ)
  refine ⟨fun hc ↦ ?_, fun ⟨m, x, h, hx⟩ ↦ hx ▸
    occurringClasses_iwahoriWeylLift_subset_of_hasReductionPath hI hπ.maximalIdeal_eq hu hσu h
      (mk_self_mem_occurringClasses _ _ _)⟩
  induction hm : (diagonalRootBase n).iwahoriWeylLength
    (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w) using Nat.strong_induction_on
    generalizing w with
  | _ m ih =>
  by_cases hw : (MonoidHom.id _).IsTwistedTerminal (diagonalRootBase n).iwahoriWeylLength
    (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
      ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
    (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
  · -- Only the class of the lift of `w` occurs for a terminal element `w`.
    rw [occurringClasses_iwahoriWeylLift_eq_singleton_of_isTwistedTerminal hσ hf hφ hπ hφπ hu hw,
      Set.mem_singleton_iff] at hc
    exact ⟨0, w, .refl _, hc.symm⟩
  · obtain ⟨m₁, y, hwy, hlt, hcy⟩ :=
      exists_hasReductionPath_mem_occurringClasses_of_not_isTwistedTerminal hI
        hπ.maximalIdeal_eq hu hσu hc hw
    obtain ⟨m₂, x, hyx, hx⟩ := ih _ (hm ▸ hlt) hcy rfl
    exact ⟨_, x, hwy.trans hyx, hx⟩

/-- Every `σ`-conjugacy class which occurs for `w` is the class of the lift of an element `x ≤ w` in
the Bruhat order. -/
theorem exists_iwahoriWeylBruhatLE_mk_eq_of_mem_occurringClasses
    (hc : c ∈ occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u w)) :
    ∃ x, (diagonalRootBase n).IwahoriWeylBruhatLE
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x)
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) ∧
      TwistedConjClasses.mk _ (iwahoriWeylLift u x) = c := by
  obtain ⟨m, y, hwy, rfl⟩ := (mem_occurringClasses_iwahoriWeylLift_iff_exists_hasReductionPath
    hσ hf hφ hπ hφπ hu).1 hc
  obtain ⟨x, hyx, hxw⟩ := Base.exists_twistedReduces_iwahoriWeylBruhatLE_of_hasReductionPath
    (fun s ↦ ⟨s, rfl⟩) hwy
  obtain ⟨x, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv _).surjective x
  exact ⟨x, hxw, mk_iwahoriWeylLift_eq_of_mk_eq (by rw [hu, hσ, hφπ]) hyx.mk_eq_mk⟩

/-- **Reduction paths to the generic class.** Suppose that there is a reduction path from `w` to
`x`, that no reduction of `x` is shorter than `x`, and that the number `m` of steps `f ↦ s f` of the
path is `ℓ(w) - ℓ(x)`, so that no step lowers the length by two. Then the class of the lift of `x`
is the generic class of `w`. -/
theorem isGenericClass_mk_iwahoriWeylLift_of_hasReductionPath {m : ℕ}
    (hwx : (MonoidHom.id _).HasReductionPath (diagonalRootBase n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s)) m
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
      (diagonalExtendedAffineWeylGroupMulEquiv _ x))
    (hx : (MonoidHom.id _).IsTwistedTerminal (diagonalRootBase n).iwahoriWeylLength
      (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x))
    (hm : (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x) + m =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)) :
    IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u x)) := by
  refine isGenericClass_iff.2 ⟨(mem_occurringClasses_iwahoriWeylLift_iff_exists_hasReductionPath
    hσ hf hφ hπ hφπ hu).2 ⟨m, x, hwx, rfl⟩, fun d hd ↦ ?_⟩
  obtain ⟨y, hyw, rfl⟩ :=
    exists_iwahoriWeylBruhatLE_mk_eq_of_mem_occurringClasses.{v} hσ hf hφ hπ hφπ hu hd
  exact (newtonLE_mk_iwahoriWeylLift_iff (by rw [hu, hσ, hφπ])
    (IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ))
    (by simp [hu, IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ])).2
      (hyw.rootConeLE_dominantNewtonPoint_of_hasReductionPath hwx hx hm)

/-- **The generic class of an Iwahori double coset exists**, for every element `w` of the
Iwahori–Weyl group of `GL_(n+1)`. It is the class of the lift of an element `x ≤ w` in the Bruhat
order, and the classes of the lifts of all `y ≤ w` lie below it in the Newton order. -/
theorem exists_isGenericClass_iwahoriWeylLift
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ x, (diagonalRootBase n).IwahoriWeylBruhatLE
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x)
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) ∧
      IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u x)) ∧
      ∀ y, (diagonalRootBase n).IwahoriWeylBruhatLE
          (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ y)
          (diagonalExtendedAffineWeylGroupMulEquiv _ w) →
        (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u y)).NewtonLE (u : L)
          (.mk _ (iwahoriWeylLift u x)) := by
  have hσu : σ u = u := by rw [hu, hσ, hφπ]
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ)
  have hvu : (IsDiscreteValuationRing.maximalIdeal O).valuation L u ≠ 1 := by
    simp [hu, IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ]
  obtain ⟨m, y, hwy, hyt, hm, hy⟩ :=
    (diagonalRootBase n).exists_hasReductionPath_forall_rootConeLE_dominantNewtonPoint
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w)
  obtain ⟨y, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv _).surjective y
  have hc := isGenericClass_mk_iwahoriWeylLift_of_hasReductionPath hσ hf hφ hπ hφπ hu hwy hyt hm
  obtain ⟨x, hxw, hxy⟩ := exists_iwahoriWeylBruhatLE_mk_eq_of_mem_occurringClasses.{v}
    hσ hf hφ hπ hφπ hu (isGenericClass_iff.1 hc).1
  have hle (z) (hz : (diagonalRootBase n).IwahoriWeylBruhatLE
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ z)
      (diagonalExtendedAffineWeylGroupMulEquiv _ w)) :
      (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u z)).NewtonLE (u : L)
        (.mk _ (iwahoriWeylLift u x)) :=
    hxy ▸ (newtonLE_mk_iwahoriWeylLift_iff hσu hv hvu).2 (hy _ hz)
  exact ⟨x, hxw, hxy ▸ hc, hle⟩

/-- **The generic class bounds the classes in the closure of the double coset**: if `x ≤ w` in the
Bruhat order, then every class which occurs for `x` lies below the generic class of `w` in the
Newton order. In particular this holds for the generic class of `x`. -/
theorem IsGenericClass.newtonLE_of_iwahoriWeylBruhatLE
    (hxw : (diagonalRootBase n).IwahoriWeylBruhatLE
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x)
      (diagonalExtendedAffineWeylGroupMulEquiv _ w))
    (hc : IsGenericClass σ (u : L) I (iwahoriWeylLift u w) c)
    (hd : d ∈ occurringClasses (GeneralLinearGroup.map σ) I (iwahoriWeylLift u x)) :
    d.NewtonLE (u : L) c := by
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ)
  have hvu : (IsDiscreteValuationRing.maximalIdeal O).valuation L u ≠ 1 := by
    simp [hu, IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ]
  obtain ⟨y, hyx, rfl⟩ :=
    exists_iwahoriWeylBruhatLE_mk_eq_of_mem_occurringClasses.{v} hσ hf hφ hπ hφπ hu hd
  obtain ⟨z, -, hz, hle⟩ := exists_isGenericClass_iwahoriWeylLift.{v} hσ hf hφ hπ hφπ hu w
  exact (hle y (hyx.trans hxw)).trans hv hvu
    ((isGenericClass_iff.1 hc).2 _ (isGenericClass_iff.1 hz).1)

/-- **The generic class has the greatest Newton point below `w`.** For `x ≤ w` in the Bruhat order,
the class of the lift of `x` is the generic class of `w` if and only if the dominant Newton points
of all `y ≤ w` lie below the one of `x` in the dominance order. -/
theorem isGenericClass_mk_iwahoriWeylLift_iff
    (hxw : (diagonalRootBase n).IwahoriWeylBruhatLE
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x)
      (diagonalExtendedAffineWeylGroupMulEquiv _ w)) :
    IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u x)) ↔
      ∀ y, (diagonalRootBase n).IwahoriWeylBruhatLE y
          (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w) →
        ((diagonalRootDatum.{v} (n + 1)).flip.baseChange ℚ).rootConeLE
          ((diagonalRootBase n).flip.baseChange ℚ)
          ((diagonalRootBase n).dominantNewtonPoint (.id _) y)
          ((diagonalRootBase n).dominantNewtonPoint (.id _)
            (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x)) := by
  have hσu : σ u = u := by rw [hu, hσ, hφπ]
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ)
  have hvu : (IsDiscreteValuationRing.maximalIdeal O).valuation L u ≠ 1 := by
    simp [hu, IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ]
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv _).surjective y
    exact (newtonLE_mk_iwahoriWeylLift_iff hσu hv hvu).1
      (h.newtonLE_of_iwahoriWeylBruhatLE hσ hf hφ hπ hφπ hu hy (mk_self_mem_occurringClasses _ _ _))
  · obtain ⟨z, hzw, hz, hle⟩ := exists_isGenericClass_iwahoriWeylLift.{v} hσ hf hφ hπ hφπ hu w
    rwa [((newtonLE_mk_iwahoriWeylLift_iff hσu hv hvu).2 (h _ hzw)).antisymm hv hvu hσu
      (fun _ ↦ IsLocalRing.exists_minimalPeriod_eq_of_injective (IsFractionRing.injective O L)
        hσ hf hφ) (hle x hxw)] at hz

end DiscreteValuationRing

section WittVector

open scoped Isocrystal

/-- **The generic class exists over the Witt vectors** of an algebraically closed field of
characteristic `p`: for the Frobenius of `K(p, k)` and the lifts of the elements of the
Iwahori–Weyl group for the uniformizer `p`, the generic class of `w` is the class of the lift of an
element `x ≤ w`, and the classes of the lifts of all `y ≤ w` lie below it. -/
theorem exists_isGenericClass_iwahoriWeylLift_wittVector {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [IsAlgClosed k] [CharP k p] {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p) {n : ℕ}
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ x, (diagonalRootBase n).IwahoriWeylBruhatLE
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x)
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) ∧
      IsGenericClass φ(p, k) (u : K(p, k))
        ((iwahori (Fin (n + 1)) (_root_.WittVector p k)).map
          (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k))))
        (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u x)) ∧
      ∀ y, (diagonalRootBase n).IwahoriWeylBruhatLE
          (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ y)
          (diagonalExtendedAffineWeylGroupMulEquiv _ w) →
        (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) (iwahoriWeylLift u y)).NewtonLE
          (u : K(p, k)) (.mk _ (iwahoriWeylLift u x)) :=
  exists_isGenericClass_iwahoriWeylLift (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) w

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

/-- **The generic class exists over `Breve E`**, for the arithmetic Frobenius of a nonarchimedean
local field `E` of any characteristic and the lifts of the elements of the Iwahori–Weyl group for a
uniformizer of `E`: the generic class of `w` is the class of the lift of an element `x ≤ w`, and the
classes of the lifts of all `y ≤ w` lie below it. -/
theorem exists_isGenericClass_iwahoriWeylLift_breve {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π)
    {u : (Breve E)ˣ} (hu : (u : Breve E) = algebraMap E (Breve E) π) {n : ℕ}
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ x, (diagonalRootBase n).IwahoriWeylBruhatLE
        (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ x)
        (diagonalExtendedAffineWeylGroupMulEquiv _ w) ∧
      IsGenericClass (frobenius E : Breve E →+* Breve E) (u : Breve E)
        ((iwahori (Fin (n + 1)) 𝒪[Breve E]).map
          (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E))))
        (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u x)) ∧
      ∀ y, (diagonalRootBase n).IwahoriWeylBruhatLE
          (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ y)
          (diagonalExtendedAffineWeylGroupMulEquiv _ w) →
        (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
          (iwahoriWeylLift u y)).NewtonLE (u : Breve E) (.mk _ (iwahoriWeylLift u x)) := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, hϖ, hφϖ, hϖπ⟩ := h hπ
  exact exists_isGenericClass_iwahoriWeylLift hσ hf hφ hϖ hφϖ (hu.trans hϖπ.symm) w

end LocalField

end TauCeti.ADLV
