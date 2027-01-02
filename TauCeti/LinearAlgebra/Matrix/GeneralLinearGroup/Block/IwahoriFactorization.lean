/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.CentralTorus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.GroupTheory.Coset.Card

/-!
# Iwahori factorizations of the principal congruence subgroups of `GL_n`

Let `O → L` be a homomorphism of commutative rings and `J` an ideal of `O` contained in the Jacobson
radical. The image `K_J` in `GL_m(L)` of the principal congruence subgroup of level `J` of
`GL_m(O)` has an Iwahori factorization with respect to every standard parabolic subgroup: with
unique block upper unitriangular, block diagonal and block lower unitriangular factors for a ranking
`b` of the indices.

The block-scalar matrix of a family `a` of units of `L` is positive for `K_J`, for every ideal `J`,
if the ratios `a x / a y` for blocks `x < y` are images of elements of `O`. For instance, if `ϖ` is
the image of an element of `O`, the block-central cocharacters `ν_a(ϖ)` with `a` antitone on the
blocks are positive. Strictly positive elements over a
discretely valued field are in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence`.

## Main results

* `TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk`: the factorization, with unique factors.
* `TauCeti.leviBlockScalar_mem_positiveSubmonoid`: positive elements;
  `TauCeti.blockCocharacter_mem_positiveSubmonoid` is the case of the cocharacters.
* `TauCeti.relIndex_conjAct_diagGL_smul_sup_center`: the index of `K_J ∩ c K_J c⁻¹` in `K_J`, for a
  diagonal matrix `c`, is the same modulo the centre.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Matrix OrderDual
open scoped Pointwise

namespace TauCeti

open BlockTriangularGroup

variable {I β O L : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] [CommRing O]
  [CommRing L] [Algebra O L] {b : I → β} {J : Ideal O}

/-- **Positive block-scalar matrices.** If the ratios `a (b i) / a (b j)` for `b i < b j` are images
of elements of `O`, then the block-scalar matrix of `a` is positive for the principal congruence
subgroups. -/
theorem leviBlockScalar_mem_positiveSubmonoid {a : β → Lˣ}
    (ha : ∀ ⦃i j⦄, b i < b j → (a (b i) : L) * ((a (b j))⁻¹ : Lˣ) ∈ Set.range (algebraMap O L)) :
    leviBlockScalar b a ∈
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L))).positiveSubmonoid (unitriangularSubgroup b L)
          (unitriangularSubgroup (toDual ∘ b) L) (leviSubgroup b L).subtype := by
  rw [Subgroup.mem_positiveSubmonoid_iff, Subgroup.subtype_apply, coe_leviBlockScalar,
    coe_blockScalar]
  have hle : (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (⊤ * J))).ker.map
      (GeneralLinearGroup.map (algebraMap O L)) ≤ (GeneralLinearGroup.map (n := I)
        (Ideal.Quotient.mk J)).ker.map (GeneralLinearGroup.map (algebraMap O L)) :=
    Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono Ideal.mul_le_right)
  refine ⟨fun u hu ↦ Subgroup.mem_inf.2 ⟨hle ?_, ?_⟩, fun u hu ↦ ?_⟩
  · exact diagGL_mul_mul_inv_mem_map_ker (fun i j hij ↦ by simpa using ha hij) hu.2 hu.1
  · exact diagGL_mul_mul_inv_mem_unitriangularSubgroup _ hu.2
  · have hinv : GeneralLinearGroup.diagonal (fun i ↦ (a (b i))⁻¹) =
        (GeneralLinearGroup.diagonal fun i ↦ a (b i))⁻¹ :=
      map_inv GeneralLinearGroup.diagonal fun i ↦ a (b i)
    have h := diagGL_mul_mul_inv_mem_map_ker (J' := ⊤) (c := fun i ↦ (a (b i))⁻¹)
      (fun i j hij ↦ by simpa [mul_comm] using ha (toDual_lt_toDual.1 hij)) hu.2 hu.1
    have h' := diagGL_mul_mul_inv_mem_unitriangularSubgroup (fun i ↦ (a (b i))⁻¹) hu.2
    rw [hinv, inv_inv] at h h'
    exact Subgroup.mem_inf.2 ⟨hle h, h'⟩

/-- **The block-central cocharacters with antitone exponents are positive** for the principal
congruence subgroups: if `ϖ` is the image of an element of `O` and `a` is antitone on the values of
`b`, then `ν_a(ϖ)` is positive. -/
theorem blockCocharacter_mem_positiveSubmonoid {π : O} {ϖ : Lˣ} (hπ : algebraMap O L π = ϖ)
    {a : β → ℤ} (ha : AntitoneOn a (Set.range b)) :
    (⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ : leviSubgroup b L) ∈
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L))).positiveSubmonoid (unitriangularSubgroup b L)
          (unitriangularSubgroup (toDual ∘ b) L) (leviSubgroup b L).subtype := by
  rw [← leviBlockScalar_zpow]
  refine leviBlockScalar_mem_positiveSubmonoid fun i j hij ↦ ?_
  rw [← Units.val_mul, ← _root_.zpow_sub]
  exact Set.image_subset_range _ _ <| zpow_mem_image_span_pow (k := 0) hπ <| by
    simpa using ha ⟨i, rfl⟩ ⟨j, rfl⟩ hij.le

/-- **The Iwahori factorization of a principal congruence subgroup.** If `J` lies in the Jacobson
radical of `O`, then every matrix over `O` congruent to `1` modulo `J` is the product of a block
upper unitriangular, a block diagonal and a block lower unitriangular matrix congruent to `1`
modulo `J`, and these factors are unique. This is stated for the images of these matrices in
`GL_m(L)`. -/
theorem hasIwahoriFactorization_map_ker_map_quotientMk (hJ : J ≤ Ring.jacobson O) :
    ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap O L))).HasIwahoriFactorization
        (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
        (leviSubgroup b L).subtype := by
  refine Subgroup.hasIwahoriFactorization_iff.2 ⟨?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, hu, d, hd, n, hn, hudn⟩ :=
      BlockCongruenceSubgroup.exists_eq_unitriangular_mul_levi_mul_unitriangular hJ (q := q)
        (lev := b) <| (mem_blockCongruenceSubgroup_iff_of_le le_top).2 ⟨fun i j hij ↦
          GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hq (ne_of_apply_ne b hij.ne'),
          fun _ _ _ ↦ trivial⟩
    have hU := (mem_unitriangularSubgroup _).1 hu
    have hN := (mem_unitriangularSubgroup _).1 hn.1
    -- Modulo `J` the product is `1`, so each factor is `1` by uniqueness.
    obtain ⟨hu₁, hd₁, hn₁⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq (τ := b)
      (u := GeneralLinearGroup.map (Ideal.Quotient.mk J) u)
      (l := GeneralLinearGroup.map (Ideal.Quotient.mk J) n)
      ((mem_unitriangularSubgroup _).2 (hU.map (Ideal.Quotient.mk J)))
      (map_mem_leviSubgroup (Ideal.Quotient.mk J) hd)
      ((mem_unitriangularSubgroup _).2 (hN.map (Ideal.Quotient.mk J)))
      (one_mem _) (one_mem _) (one_mem _)
      (by rw [← map_mul, ← map_mul, ← hudn, MonoidHom.mem_ker.1 hq, mul_one, mul_one])
    refine ⟨GeneralLinearGroup.map (algebraMap O L) u, ⟨⟨u, hu₁, rfl⟩, ?_⟩,
      ⟨GeneralLinearGroup.map (algebraMap O L) d, map_mem_leviSubgroup _ hd⟩, ⟨d, hd₁, rfl⟩,
      GeneralLinearGroup.map (algebraMap O L) n, ⟨⟨n, hn₁, rfl⟩, ?_⟩, ?_⟩
    · exact (mem_unitriangularSubgroup _).2 (hU.map (algebraMap O L))
    · exact (mem_unitriangularSubgroup _).2 (hN.map (algebraMap O L))
    · rw [hudn, map_mul, map_mul, Subgroup.subtype_apply]
  · rintro ⟨u, d, n⟩ ⟨hu, -, hn⟩ ⟨u', d', n'⟩ ⟨hu', -, hn'⟩ h
    obtain ⟨h₁, h₂, h₃⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq hu.2 d.property hn.2
      hu'.2 d'.property hn'.2 h
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) h₃)

/-- **Conjugates of a principal congruence subgroup modulo the centre.** Let `J` lie in the Jacobson
radical of `O`. For a diagonal matrix `c` over `L` and the principal congruence subgroup `K` of
level `J`, the index of `K ∩ c K c⁻¹` in `K` does not change when `c K c⁻¹` is enlarged by the
centre of `GL_m(L)`. -/
theorem relIndex_conjAct_diagGL_smul_sup_center (hJ : J ≤ Ring.jacobson O) (c : I → Lˣ) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal c) •
        (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
          (GeneralLinearGroup.map (algebraMap O L)) ⊔ Subgroup.center (GL I L)).relIndex
        ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
          (GeneralLinearGroup.map (algebraMap O L))) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal c) •
        (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
          (GeneralLinearGroup.map (algebraMap O L))).relIndex
        ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
          (GeneralLinearGroup.map (algebraMap O L))) := by
  refine Subgroup.relIndex_conjAct_smul_sup_center ?_
  rintro _ ⟨k, hk, rfl⟩ z hz ⟨x, hx, hxz⟩
  cases isEmpty_or_nonempty I with
  | inl _ => exact Subsingleton.elim 1 z ▸ one_mem _
  | inr _ =>
    have i := Classical.arbitrary I
    rw [GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨t, rfl⟩ := hz
    have hku := GeneralLinearGroup.isUnit_apply_self_of_mem_ker_map_quotientMk hJ hk i
    have hxu := GeneralLinearGroup.isUnit_apply_self_of_mem_ker_map_quotientMk hJ hx i
    -- The entries at `(i, i)` show that `t` is the image of the unit `(k i i)⁻¹ * x i i`.
    have h := congrArg (fun g : GL I L ↦ (g : Matrix I I L) i i) hxz
    simp only [Units.val_mul _ (GeneralLinearGroup.scalar I t : GL I L),
      GeneralLinearGroup.coe_scalar, scalar_apply, Matrix.mul_diagonal,
      diagGL_mul_mul_inv_apply_self, GeneralLinearGroup.map_apply] at h
    refine ⟨GeneralLinearGroup.scalar I (hku.unit⁻¹ * hxu.unit),
      (GeneralLinearGroup.scalar_mem_ker_map_quotientMk_iff I J _).2 ?_, ?_⟩
    · have h1 : ((hku.unit⁻¹ * hxu.unit : Oˣ) : O) - 1 =
          (hku.unit⁻¹ : Oˣ) * ((x i i - 1) - (k i i - 1)) := by
        rw [sub_sub_sub_cancel_right, mul_sub, IsUnit.val_inv_mul, Units.val_mul, hxu.unit_spec]
      rw [h1]
      exact J.mul_mem_left _ (J.sub_mem
        (by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 hx i i)
        (by simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff J).1 hk i i))
    · rw [GeneralLinearGroup.map_scalar, map_mul, map_inv]
      refine congrArg _ (inv_mul_eq_of_eq_mul (Units.ext ?_))
      simpa using h

end TauCeti
