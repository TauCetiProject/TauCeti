/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.VirtualDimension
public import TauCeti.NumberTheory.HeckeStacks.ADLV.GenericClass.DominantTranslation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance
import TauCeti.Dynamics.PeriodicPts.MulHom
import TauCeti.NumberTheory.HeckeStacks.ADLV.Straight

/-!
# Cordial elements for `GL_n`

Let `w` be an element of the Iwahori–Weyl group of `GL_n` with generic class `[b_w]`
(`TauCeti.ADLV.IsGenericClass`). It is *cordial* if

`ℓ(w) - ℓ(η(w)) = ⟨ν, 2ρ⟩ - def`,

where `ν` and `def` are the dominant Newton point and the defect of `[b_w]`, and `η(w) = y x` is the
finite factor of `w = x t_λ y` with `t_λ y` of minimal length in its coset
(`RootPairing.Base.finiteFactor`). The group is split, so the Frobenius does not occur in the finite
factor. The Newton point and the defect of a class are those of a straight element of the
Iwahori–Weyl group whose lift lies in the class. They do not depend on this element, because
straight elements with `σ`-conjugate lifts are conjugate
(`TauCeti.ADLV.mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight`).

Equivalently the virtual dimension of `w` and `[b_w]` is `ℓ(w) - ⟨ν, 2ρ⟩`, which is the expected
dimension of the affine Deligne–Lusztig variety of the generic class.

The elements `x t_λ`, and the elements `w₀ t_λ y` of the dominant chamber, are cordial. In both
cases the generic class is that of the straight element `t_λ`, which has defect zero, and
`ℓ(w) = ℓ(η(w)) + ℓ(t_λ)`.

## Main definitions

* `TauCeti.ADLV.IsCordial`: cordial elements.

## Main results

* `TauCeti.ADLV.isCordial_iff_of_isStraight`: the defining equality can be checked for any straight
  element whose lift lies in the generic class.
* `TauCeti.ADLV.isCordial_iff_virtualDimension_eq_of_isStraight`: the criterion with the virtual
  dimension.
* `TauCeti.ADLV.IsGenericClass.isCordial`: if the class of `t_λ` is generic for `w`, with `λ`
  dominant, and `ℓ(w) = ℓ(η(w)) + ℓ(t_λ)`, then `w` is cordial.
* `TauCeti.ADLV.isCordial_inr_mul_inl` and `TauCeti.ADLV.isCordial_revPerm_mul_inl_mul_inr`: the
  elements `x t_λ` and `w₀ t_λ y` are cordial.
* `TauCeti.ADLV.isCordial_wittVector_inr_mul_inl`,
  `TauCeti.ADLV.isCordial_wittVector_revPerm_mul_inl_mul_inr`,
  `TauCeti.ADLV.isCordial_breve_inr_mul_inl` and
  `TauCeti.ADLV.isCordial_breve_revPerm_mul_inl_mul_inr`: the same over the fraction field of the
  Witt vectors, and over `Breve E`.

## References

* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math.
  Pi 9 (2021), e9, §4.1, Theorem 4.2 and §4.4.
* E. Milićević and E. Viehmann, *Generic Newton points and the Newton poset in Iwahori-double
  cosets*, Forum Math. Sigma 8 (2020), e50, Definition 3.14.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom RootPairing RootPairing.Base
  TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component]

/-- The Iwahori–Weyl group of `GL_(n+1)` in the coordinates `ℤ ^ (n + 1) ⋊ S_(n + 1)`. -/
local notation "𝒲" =>
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))
/-- The root datum of `GL_(n+1)`. -/
local notation "𝒫" => (diagonalRootDatum (n + 1) :
  RootDatum _ ((ULift (Fin (n + 1)) : Type) →₀ ℤ) ((ULift (Fin (n + 1)) : Type) → ℤ))
/-- The standard base. -/
local notation "Δ" => (diagonalRootBase n : RootPairing.Base 𝒫)
/-- The identification of the Iwahori–Weyl group with the group of the root datum. -/
local notation "ℰ" => (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) :
  𝒲 ≃* RootPairing.extendedAffineWeylGroup 𝒫)

section Field

variable {L : Type*} [Field L] {σ : L →+* L} {I : Subgroup (GL (Fin (n + 1)) L)} {u : Lˣ}
  {w v : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

/-- **Cordial elements.** Let `u` be an element of the field `L` with endomorphism `σ`. An element
`w` of the Iwahori–Weyl group of `GL_(n+1)` is cordial for the subgroup `I` if its generic class is
the class of the lift of a straight element `v`, and `ℓ(w) - ℓ(η(w)) = ⟨ν, 2ρ⟩ - def(v)` for the
dominant Newton point `ν` of `v`. The length of the finite factor `η(w)` is its number of
inversions. -/
def IsCordial (σ : L →+* L) (I : Subgroup (GL (Fin (n + 1)) L)) (u : Lˣ) (w : 𝒲) : Prop :=
  ∃ v : 𝒲, (MonoidHom.id _).IsStraight (Δ).iwahoriWeylLength (ℰ v) ∧
    IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u v)) ∧
    ((Δ).iwahoriWeylLength (ℰ w) - (inversions 𝒫 Δ ((Δ).finiteFactor 1 (ℰ w))).ncard : ℚ) =
      ((𝒫).baseChange ℚ).toLinearMap (twoWeylVector ((𝒫).baseChange ℚ) ((Δ).baseChange ℚ))
        ((Δ).dominantNewtonPoint (.id _) (ℰ v)) - (𝒫).defect 1 (ℰ v)

/-- Unfolding `TauCeti.ADLV.IsCordial`. -/
theorem isCordial_iff : IsCordial σ I u w ↔
    ∃ v : 𝒲, (MonoidHom.id _).IsStraight (Δ).iwahoriWeylLength (ℰ v) ∧
      IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u v)) ∧
      ((Δ).iwahoriWeylLength (ℰ w) - (inversions 𝒫 Δ ((Δ).finiteFactor 1 (ℰ w))).ncard : ℚ) =
        ((𝒫).baseChange ℚ).toLinearMap (twoWeylVector ((𝒫).baseChange ℚ) ((Δ).baseChange ℚ))
          ((Δ).dominantNewtonPoint (.id _) (ℰ v)) - (𝒫).defect 1 (ℰ v) :=
  Iff.rfl

/-- **Cordiality does not depend on the straight element**: if `v` is straight and its lift lies in
the generic class of `w`, then `w` is cordial if and only if `ℓ(w) - ℓ(η(w)) = ⟨ν, 2ρ⟩ - def(v)` for
the dominant Newton point `ν` of `v`. Here `σ` preserves a valuation `val` with `val u ≠ 1`, fixes
`u` and has elements of every minimal period. -/
theorem isCordial_iff_of_isStraight {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {val : Valuation L Γ₀} (hval : ∀ x, val (σ x) = val x) (hvu : val u ≠ 1) (hu : σ u = u)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n)
    (hv : (MonoidHom.id _).IsStraight (Δ).iwahoriWeylLength (ℰ v))
    (h : IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u v))) :
    IsCordial σ I u w ↔
      ((Δ).iwahoriWeylLength (ℰ w) - (inversions 𝒫 Δ ((Δ).finiteFactor 1 (ℰ w))).ncard : ℚ) =
        ((𝒫).baseChange ℚ).toLinearMap (twoWeylVector ((𝒫).baseChange ℚ) ((Δ).baseChange ℚ))
          ((Δ).dominantNewtonPoint (.id _) (ℰ v)) - (𝒫).defect 1 (ℰ v) := by
  refine ⟨fun ⟨v', hv', h', heq⟩ ↦ ?_, fun heq ↦ ⟨v, hv, h, heq⟩⟩
  obtain ⟨g, hg⟩ := TwistedConjClasses.mk_eq_mk_iff.1 <|
    (mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight hv' hval hu hvu hv).1
      (h'.eq hval hvu hu hper h)
  have hdef := (𝒫).defect_mul_mul_inv 1 (ℰ v) g
  rw [map_one, MulAut.one_apply] at hdef
  rwa [← hg, (Δ).dominantNewtonPoint_mul_mul_inv _
    (mem_periodicPts_monoidHom_id g), id_apply, hdef] at heq

/-- **Cordiality and the virtual dimension**: if `v` is straight and its lift lies in the generic
class of `w`, then `w` is cordial if and only if the virtual dimension of `w` and `v` is
`ℓ(w) - ⟨ν, 2ρ⟩`, for the dominant Newton point `ν` of `v`. Here `σ` preserves a valuation `val`
with `val u ≠ 1`, fixes `u` and has elements of every minimal period. -/
theorem isCordial_iff_virtualDimension_eq_of_isStraight {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {val : Valuation L Γ₀} (hval : ∀ x, val (σ x) = val x)
    (hvu : val u ≠ 1) (hu : σ u = u) (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n)
    (hv : (MonoidHom.id _).IsStraight (Δ).iwahoriWeylLength (ℰ v))
    (h : IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u v))) :
    IsCordial σ I u w ↔ (Δ).virtualDimension 1 (ℰ w) (ℰ v) = (Δ).iwahoriWeylLength (ℰ w) -
      ((𝒫).baseChange ℚ).toLinearMap (twoWeylVector ((𝒫).baseChange ℚ) ((Δ).baseChange ℚ))
        ((Δ).dominantNewtonPoint (.id _) (ℰ v)) := by
  have hid : ((𝒫).conjExtendedAffineWeylGroup ((1 : (Δ).basedAut) : (𝒫).Aut)).toMonoidHom =
      .id _ := by ext1; simp
  rw [isCordial_iff_of_isStraight hval hvu hu hper hv h, virtualDimension_eq_twoWeylVector, hid,
    OneMemClass.coe_one]
  constructor <;> intro h <;> linarith

variable {a : Fin (n + 1) → Multiplicative ℤ}

/-- If `λ` is decreasing, the class of `t_λ` is the generic class of `w`, and
`ℓ(w) = ℓ(η(w)) + ℓ(t_λ)`, then `w` is cordial. -/
theorem IsGenericClass.isCordial
    (h : IsGenericClass σ (u : L) I (iwahoriWeylLift u w) (.mk _ (iwahoriWeylLift u (.inl a))))
    (ha : Antitone a) (hw : (Δ).iwahoriWeylLength (ℰ w) =
      (inversions 𝒫 Δ ((Δ).finiteFactor 1 (ℰ w))).ncard + (Δ).iwahoriWeylLength (ℰ (.inl a))) :
    IsCordial σ I u w := by
  have hstr : (MonoidHom.id _).IsStraight (Δ).iwahoriWeylLength (ℰ (.inl a)) := by
    rw [diagonalExtendedAffineWeylGroupMulEquiv_inl]
    exact isStraight_cocharacterTranslation (one_mem _) (fun _ ↦ by simp)
      (mem_dominantChamber_flip_diagonalRootBase_iff.2 ha)
  refine ⟨.inl a, hstr, h, ?_⟩
  rw [hw, ← (isStraight_iff_iwahoriWeylLength_eq (one_mem _) (fun _ ↦ by simp)
    (mem_periodicPts_monoidHom_id _)).1 hstr,
    diagonalExtendedAffineWeylGroupMulEquiv_inl, defect_cocharacterTranslation]
  push_cast
  ring

/-- **The length of `x t_λ`** for a decreasing vector `λ` is `ℓ(η(x t_λ)) + ℓ(t_λ)`. -/
theorem iwahoriWeylLength_inr_mul_inl (ha : Antitone a) (x : Perm (Fin (n + 1))) :
    (Δ).iwahoriWeylLength (ℰ (.inr x * .inl a)) =
      (inversions 𝒫 Δ ((Δ).finiteFactor 1 (ℰ (.inr x * .inl a)))).ncard +
        (Δ).iwahoriWeylLength (ℰ (.inl a)) := by
  have hlam := (mem_dominantChamber_flip_diagonalRootBase_iff.{0} (n := n)
    (x := fun i ↦ (a i.down).toAdd)).2 ha
  rw [map_mul, diagonalExtendedAffineWeylGroupMulEquiv_inl,
    diagonalExtendedAffineWeylGroupMulEquiv_inr,
    iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
      _ hlam, finiteFactor_weylGroupToExtendedAffine_mul,
    normalFormLeft_cocharacterTranslation hlam, normalFormRight_cocharacterTranslation hlam]
  simp

/-- **The length of `w₀ t_λ y`** is `ℓ(η(w₀ t_λ y)) + ℓ(t_λ)`, where `w₀` is the longest
permutation, `λ` is a decreasing vector and `y` is a permutation such that no inversion of `y⁻¹` is
orthogonal to `λ`. -/
theorem iwahoriWeylLength_revPerm_mul_inl_mul_inr (ha : Antitone a) {y : Perm (Fin (n + 1))}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    (Δ).iwahoriWeylLength (ℰ (.inr Fin.revPerm * .inl a * .inr y)) =
      (inversions 𝒫 Δ ((Δ).finiteFactor 1 (ℰ (.inr Fin.revPerm * .inl a * .inr y)))).ncard +
        (Δ).iwahoriWeylLength (ℰ (.inl a)) := by
  have hlam := (mem_dominantChamber_flip_diagonalRootBase_iff.{0} (n := n)
    (x := fun i ↦ (a i.down).toAdd)).2 ha
  let fin (z : Perm (Fin (n + 1))) : (𝒫).weylGroup :=
    (𝒫).extendedAffineWeylGroupToWeylGroup (ℰ (.inr z))
  have hfin (z) : ℰ (.inr z) = (𝒫).weylGroupToExtendedAffine (fin z) := by simp [fin]
  have hy' : ∀ p ∈ inversions 𝒫 Δ (fin y)⁻¹, (𝒫).root' p (fun i ↦ (a i.down).toAdd) ≠ 0 := by
    intro p hp
    rw [← map_inv, ← map_inv, ← map_inv, mem_inversions_diagonalExtendedAffineWeylGroupMulEquiv_iff]
      at hp
    rw [diagonalRootDatum_root'_apply, sub_ne_zero]
    exact Multiplicative.toAdd.injective.ne (hy _ _ hp.1 hp.2)
  have hlong : fin Fin.revPerm = longestElement 𝒫 Δ := by
    rw [eq_longestElement_iff]
    ext p
    rw [mem_inversions_diagonalExtendedAffineWeylGroupMulEquiv_iff, mem_posRoots,
      diagonalRootBase_isPos_iff]
    simp
  have hf : ℰ (.inr Fin.revPerm * .inl a * .inr y) =
      (𝒫).weylGroupToExtendedAffine (fin Fin.revPerm) *
        ((𝒫).cocharacterTranslation (.ofAdd fun i ↦ (a i.down).toAdd) *
          (𝒫).weylGroupToExtendedAffine (fin y)) := by
    rw [mul_assoc, map_mul, map_mul, hfin, hfin, diagonalExtendedAffineWeylGroupMulEquiv_inl]
  rw [hf, ← (Δ).iwahoriWeylLength_finiteFactor_mul_of_normalFormLeft_eq_longestElement 1
    ((normalFormLeft_eq hlam hy' _).trans hlong), iwahoriWeylLength_finiteFactor_mul,
    normalFormCocharacter_eq hlam hy', diagonalExtendedAffineWeylGroupMulEquiv_inl]

end Field

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {u : Lˣ} (hu : (u : L) = algebraMap O L π) {a : Fin (n + 1) → Multiplicative ℤ}
  (ha : Antitone a)

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

include hσ hf hφ hπ hφπ hu ha

/-- **The element `x t_λ` is cordial** for the Iwahori subgroup, for every decreasing vector `λ` and
every permutation `x`. -/
theorem isCordial_inr_mul_inl (x : Perm (Fin (n + 1))) : IsCordial σ I u (.inr x * .inl a) :=
  (isGenericClass_inr_mul_inl hσ hf hφ hπ hφπ hu ha x).isCordial ha
    (iwahoriWeylLength_inr_mul_inl ha x)

/-- **The element `w₀ t_λ y` is cordial** for the Iwahori subgroup, where `w₀` is the longest
permutation, `λ` is a decreasing vector and `y` is a permutation such that no inversion of `y⁻¹` is
orthogonal to `λ`. -/
theorem isCordial_revPerm_mul_inl_mul_inr {y : Perm (Fin (n + 1))}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    IsCordial σ I u (.inr Fin.revPerm * .inl a * .inr y) :=
  (isGenericClass_revPerm_mul_inl_mul_inr hσ hf hφ hπ hφπ hu ha hy).isCordial ha
    (iwahoriWeylLength_revPerm_mul_inl_mul_inr ha hy)

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p) {a : Fin (n + 1) → Multiplicative ℤ} (ha : Antitone a)

/-- The Iwahori subgroup of `GL_(n+1)(K(p, k))`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))
    (iwahori (Fin (n + 1)) (_root_.WittVector p k))

include hu ha

/-- **The element `x t_λ` is cordial over the Witt vectors** of an algebraically closed field of
characteristic `p`, for the Frobenius of `K(p, k)`, the uniformizer `p`, every decreasing vector `λ`
and every permutation `x`. -/
theorem isCordial_wittVector_inr_mul_inl (x : Perm (Fin (n + 1))) :
    IsCordial φ(p, k) I u (.inr x * .inl a) :=
  (isGenericClass_wittVector_inr_mul_inl hu ha x).isCordial ha (iwahoriWeylLength_inr_mul_inl ha x)

/-- **The element `w₀ t_λ y` is cordial over the Witt vectors** of an algebraically closed field of
characteristic `p`, for the Frobenius of `K(p, k)` and the uniformizer `p`. Here `w₀` is the longest
permutation, `λ` is a decreasing vector and `y` is a permutation such that no inversion of `y⁻¹` is
orthogonal to `λ`. -/
theorem isCordial_wittVector_revPerm_mul_inl_mul_inr {y : Perm (Fin (n + 1))}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    IsCordial φ(p, k) I u (.inr Fin.revPerm * .inl a * .inr y) :=
  (isGenericClass_wittVector_revPerm_mul_inl_mul_inr hu ha hy).isCordial ha
    (iwahoriWeylLength_revPerm_mul_inl_mul_inr ha hy)

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π)
  {u : (Breve E)ˣ} (hu : (u : Breve E) = algebraMap E (Breve E) π)
  {a : Fin (n + 1) → Multiplicative ℤ} (ha : Antitone a)

/-- The Iwahori subgroup of `GL_(n+1)(Breve E)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))
    (iwahori (Fin (n + 1)) 𝒪[Breve E])

include hπ hu ha

/-- **The element `x t_λ` is cordial over `Breve E`**, for the arithmetic Frobenius, a uniformizer
of the nonarchimedean local field `E`, every decreasing vector `λ` and every permutation `x`. -/
theorem isCordial_breve_inr_mul_inl (x : Perm (Fin (n + 1))) :
    IsCordial (frobenius E : Breve E →+* Breve E) I u (.inr x * .inl a) :=
  (isGenericClass_breve_inr_mul_inl hπ hu ha x).isCordial ha (iwahoriWeylLength_inr_mul_inl ha x)

/-- **The element `w₀ t_λ y` is cordial over `Breve E`**, for the arithmetic Frobenius and a
uniformizer of the nonarchimedean local field `E`. Here `w₀` is the longest permutation, `λ` is a
decreasing vector and `y` is a permutation such that no inversion of `y⁻¹` is orthogonal to `λ`. -/
theorem isCordial_breve_revPerm_mul_inl_mul_inr {y : Perm (Fin (n + 1))}
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j) :
    IsCordial (frobenius E : Breve E →+* Breve E) I u (.inr Fin.revPerm * .inl a * .inr y) :=
  (isGenericClass_breve_revPerm_mul_inl_mul_inr hπ hu ha hy).isCordial ha
    (iwahoriWeylLength_revPerm_mul_inl_mul_inr ha hy)

end LocalField

end TauCeti.ADLV
