/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The average of a normal subgroup and the group algebra of the quotient

Let `N` be a finite normal subgroup of a group `G`. The average `e_N = |N|⁻¹ ∑_{n ∈ N} n`
(`TauCeti.groupAlgebraSubgroupAverage`) is a central idempotent of `R[G]`. If `|N|` is a unit of
`R`, the kernel of `R[G] → R[G ⧸ N]` is the annihilator of `e_N`, so `R[G ⧸ N]` is the direct factor
`R[G] e_N` of `R[G]`.

The quotient is given by a surjective homomorphism `f : G →* H` with kernel `N`, for instance
`QuotientGroup.mk' N`, whose kernel is `N` by `QuotientGroup.ker_mk'`.

## Main definitions

* `TauCeti.centerGroupAlgebraSubgroupAverage`: `e_N` as an element of the centre of `R[G]`.
* `TauCeti.groupAlgebraSubgroupAverageCornerEquiv`: the isomorphism `R[G] e_N ≃ₐ[R] R[H]`.

## Main results

* `TauCeti.groupAlgebraSubgroupAverage_mem_center`: `e_N` is central.
* `TauCeti.mapDomain_groupAlgebraSubgroupAverage`: `e_N` maps to `1` in `R[H]`.
* `TauCeti.mapDomain_eq_zero_iff_mul_groupAlgebraSubgroupAverage_eq_zero`: `x ∈ R[G]` maps to `0` in
  `R[H]` exactly when `x e_N = 0`.
* `TauCeti.single_mul_eq_self_of_mul_groupAlgebraSubgroupAverage_eq_self`: `N` fixes the elements
  `b` with `b e_N = b` under left multiplication.
* `TauCeti.centerMapDomain_surjective_of_isUnit_natCard`: if `|N|` is a unit of `R`, then
  `Z(R[G]) → Z(R[H])` is surjective.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Theorem 8.5, p. 52.
-/

public section

open MonoidAlgebra

namespace TauCeti

variable {G H : Type*} [Group G] [Group H] {N : Subgroup G} [Fintype N]

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The average of a finite normal subgroup is central in the group algebra. -/
theorem groupAlgebraSubgroupAverage_mem_center (N : Subgroup G) [Fintype N] [N.Normal] :
    groupAlgebraSubgroupAverage R N ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  classical
  refine Subalgebra.mem_center_iff.2 fun x ↦ ?_
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext h
    simp only [of_apply, coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
      groupAlgebraSubgroupAverage_coeff, (inferInstance : N.Normal).mem_comm_iff (a := g⁻¹)]
  | add x y hx hy => rw [add_mul, hx, hy, mul_add]
  | smul r x hx => rw [smul_mul_assoc, hx, mul_smul_comm]

/-- The average of a finite normal subgroup, as an element of the centre of the group algebra. -/
noncomputable def centerGroupAlgebraSubgroupAverage (N : Subgroup G) [Fintype N] [N.Normal] :
    Subalgebra.center R (MonoidAlgebra R G) :=
  ⟨groupAlgebraSubgroupAverage R N, groupAlgebraSubgroupAverage_mem_center R N⟩

/-- `TauCeti.centerGroupAlgebraSubgroupAverage` is the average, read in the group algebra. -/
@[simp]
theorem coe_centerGroupAlgebraSubgroupAverage (N : Subgroup G) [Fintype N] [N.Normal] :
    (centerGroupAlgebraSubgroupAverage R N : MonoidAlgebra R G) =
      groupAlgebraSubgroupAverage R N :=
  (rfl)

/-- The central average of a finite normal subgroup is idempotent. -/
theorem isIdempotentElem_centerGroupAlgebraSubgroupAverage (N : Subgroup G) [Fintype N]
    [N.Normal] : IsIdempotentElem (centerGroupAlgebraSubgroupAverage R N) :=
  Subtype.ext (isIdempotentElem_groupAlgebraSubgroupAverage R N).eq

variable {R}

/-- An element `b` with `b e_N = b` is fixed by left multiplication by `N`. -/
theorem single_mul_eq_self_of_mul_groupAlgebraSubgroupAverage_eq_self [N.Normal]
    {b : MonoidAlgebra R G} (hb : b * groupAlgebraSubgroupAverage R N = b) {n : G} (hn : n ∈ N) :
    single n 1 * b = b := by
  have hc := Subalgebra.mem_center_iff.1 (groupAlgebraSubgroupAverage_mem_center R N) b
  rw [← hb, hc, ← mul_assoc, single_mul_groupAlgebraSubgroupAverage R N ⟨n, hn⟩]

/-- The average of a finite subgroup whose order is a unit of `R` maps to `1` in `R[H]` under a
homomorphism `G →* H` that is trivial on the subgroup. -/
theorem mapDomain_groupAlgebraSubgroupAverage (hN : IsUnit (Nat.card N : R)) {f : G →* H}
    (hf : N ≤ f.ker) : mapDomain f (groupAlgebraSubgroupAverage R N) = 1 := by
  have h (n : N) : f n = 1 := hf n.property
  rw [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum,
    subgroupCharSum_def, ← mapDomainAlgHom_apply R R f]
  simp only [map_smul, map_sum, of_apply, one_apply, one_smul, mapDomainAlgHom_apply,
    mapDomain_single, h, ← one_def, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    Ring.inverse_mul_cancel _ hN, one_smul]

/-- For a surjection `f : G →* H` whose kernel `N` is finite, of order a unit of `R`, an element of
`R[G]` maps to `0` in `R[H]` exactly when it is annihilated by the average of `N`. -/
theorem mapDomain_eq_zero_iff_mul_groupAlgebraSubgroupAverage_eq_zero
    (hN : IsUnit (Nat.card N : R)) {f : G →* H} (hf : f.ker = N) {x : MonoidAlgebra R G} :
    mapDomain f x = 0 ↔ x * groupAlgebraSubgroupAverage R N = 0 := by
  have : N.Normal := hf ▸ f.normal_ker
  have he := groupAlgebraSubgroupAverage_mem_center R N
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- The kernel of `f` acts trivially on the left ideal generated by the average.
    let I : Ideal (MonoidAlgebra R G) := Ideal.span {groupAlgebraSubgroupAverage R N}
    have htriv (n : G) (hn : n ∈ f.ker) (m : I) : of R G n • m = m := by
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 m.property
      refine Subtype.ext ?_
      rw [Submodule.coe_smul, smul_eq_mul, ← hy, Subalgebra.mem_center_iff.1 he y, ← mul_assoc,
        of_apply, single_mul_groupAlgebraSubgroupAverage R N ⟨n, hf ▸ hn⟩]
    exact congrArg Subtype.val (MonoidAlgebra.smul_eq_zero_of_mapDomainRingHom_eq_zero f htriv
      (x := x) hx ⟨_, Ideal.mem_span_singleton_self _⟩)
  · have h := congrArg (mapDomainAlgHom R R f) hx
    rwa [map_mul, mapDomainAlgHom_apply, mapDomainAlgHom_apply,
      mapDomain_groupAlgebraSubgroupAverage hN hf.ge, mul_one, map_zero] at h

/-- A central element lies below the central average exactly when it lies below the average in the
group algebra. -/
theorem mul_centerGroupAlgebraSubgroupAverage_eq_self_iff [N.Normal]
    {x : Subalgebra.center R (MonoidAlgebra R G)} :
    x * centerGroupAlgebraSubgroupAverage R N = x ↔
      (x : MonoidAlgebra R G) * groupAlgebraSubgroupAverage R N = x := by
  rw [Subtype.ext_iff, MulMemClass.coe_mul, coe_centerGroupAlgebraSubgroupAverage]

/-- The central average of a finite normal subgroup whose order is a unit of `R` maps to `1` in the
centre of `R[H]` under a surjection `G →* H` that is trivial on the subgroup. -/
theorem centerMapDomain_centerGroupAlgebraSubgroupAverage [N.Normal] (hN : IsUnit (Nat.card N : R))
    {f : G →* H} (hfs : Function.Surjective f) (hf : N ≤ f.ker) :
    centerMapDomain R f hfs (centerGroupAlgebraSubgroupAverage R N) = 1 :=
  Subtype.ext <| by
    rw [coe_centerMapDomain, coe_centerGroupAlgebraSubgroupAverage,
      mapDomain_groupAlgebraSubgroupAverage hN hf, OneMemClass.coe_one]

/-- For a surjection `f : G →* H` whose kernel `N` is finite, of order a unit of `R`, a central
element of `R[G]` maps to `0` in the centre of `R[H]` exactly when it is annihilated by the average
of `N`. -/
theorem centerMapDomain_eq_zero_iff_mul_centerGroupAlgebraSubgroupAverage_eq_zero [N.Normal]
    (hN : IsUnit (Nat.card N : R)) {f : G →* H} (hfs : Function.Surjective f) (hf : f.ker = N)
    {x : Subalgebra.center R (MonoidAlgebra R G)} :
    centerMapDomain R f hfs x = 0 ↔ x * centerGroupAlgebraSubgroupAverage R N = 0 := by
  rw [Subtype.ext_iff, coe_centerMapDomain, Subtype.ext_iff]
  exact mapDomain_eq_zero_iff_mul_groupAlgebraSubgroupAverage_eq_zero hN hf

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **Surjectivity on centres.** For a surjection `f : G →* H` whose kernel `N` has order a unit of
`R`, the map `Z(R[G]) → Z(R[H])` is surjective. A preimage `y` in `R[G]` of a central element need
not be central, but `y e_N` is, with the same image. -/
theorem centerMapDomain_surjective_of_isUnit_natCard {f : G →* H} (hfs : Function.Surjective f)
    (hN : IsUnit (Nat.card f.ker : R)) : Function.Surjective (centerMapDomain R f hfs) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (MonoidAlgebra R H)
    exact fun c ↦ ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
  have : Finite f.ker := Nat.finite_of_card_ne_zero fun h ↦
    not_isUnit_zero (M₀ := R) (by rwa [h, Nat.cast_zero] at hN)
  have := Fintype.ofFinite f.ker
  have he := Subalgebra.mem_center_iff.1 (groupAlgebraSubgroupAverage_mem_center R f.ker)
  intro c
  obtain ⟨y, hy⟩ := mapDomainAlgHom_surjective (k := R) (R := R) hfs (c : MonoidAlgebra R H)
  have hcen : y * groupAlgebraSubgroupAverage R f.ker ∈
      Subalgebra.center R (MonoidAlgebra R G) := by
    refine Subalgebra.mem_center_iff.2 fun z ↦ ?_
    have h0 : mapDomain f (z * y - y * z) = 0 := by
      rw [← mapDomainAlgHom_apply R R f, map_sub, map_mul, map_mul, hy,
        Subalgebra.mem_center_iff.1 c.property, sub_self]
    rw [mapDomain_eq_zero_iff_mul_groupAlgebraSubgroupAverage_eq_zero hN rfl, sub_mul,
      sub_eq_zero] at h0
    rw [← mul_assoc, h0, mul_assoc, mul_assoc, he z]
  refine ⟨⟨_, hcen⟩, Subtype.ext ?_⟩
  rw [mapDomainAlgHom_apply] at hy
  rw [coe_centerMapDomain, mapDomain_mul, hy, mapDomain_groupAlgebraSubgroupAverage hN le_rfl,
    mul_one]

/-- **The group algebra of a quotient by a normal subgroup of invertible order.** For a surjection
`f : G →* H` whose kernel `N` is finite, of order a unit of `R`, the group algebra `R[H]` is
isomorphic to the direct factor `R[G] e_N` of `R[G]` cut out by the average `e_N` of `N`, the
isomorphism being the restriction of `R[G] → R[H]`. -/
noncomputable def groupAlgebraSubgroupAverageCornerEquiv (hN : IsUnit (Nat.card N : R))
    (f : G →* H) (hfs : Function.Surjective f) (hf : f.ker = N) :
    (isIdempotentElem_groupAlgebraSubgroupAverage R N).Corner ≃ₐ[R] MonoidAlgebra R H :=
  have he := isIdempotentElem_groupAlgebraSubgroupAverage R N
  have h1 : mapDomainAlgHom R R f (groupAlgebraSubgroupAverage R N) = 1 :=
    (mapDomainAlgHom_apply ..).trans (mapDomain_groupAlgebraSubgroupAverage hN hf.ge)
  AlgEquiv.ofBijective (he.restrictCorner (mapDomainAlgHom R R f) h1) <| by
    have : N.Normal := hf ▸ f.normal_ker
    have hc := Subalgebra.mem_center_iff.1 (groupAlgebraSubgroupAverage_mem_center R N)
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · rw [IsIdempotentElem.restrictCorner_apply, mapDomainAlgHom_apply,
        mapDomain_eq_zero_iff_mul_groupAlgebraSubgroupAverage_eq_zero hN hf] at hx
      rw [← he.corner_val_mul x, hx, IsIdempotentElem.Corner.val_zero]
    · obtain ⟨x, rfl⟩ := mapDomainAlgHom_surjective (k := R) (R := R) hfs y
      exact ⟨he.compress x, by rw [IsIdempotentElem.restrictCorner_apply,
        he.val_compress_of_commute (hc x).symm, map_mul, h1, one_mul]⟩

variable (hN : IsUnit (Nat.card N : R)) (f : G →* H) (hfs : Function.Surjective f)
  (hf : f.ker = N)

/-- `TauCeti.groupAlgebraSubgroupAverageCornerEquiv` is the restriction of `R[G] → R[H]`. -/
@[simp]
theorem groupAlgebraSubgroupAverageCornerEquiv_apply
    (x : (isIdempotentElem_groupAlgebraSubgroupAverage R N).Corner) :
    groupAlgebraSubgroupAverageCornerEquiv hN f hfs hf x = mapDomain f x.val :=
  (AlgEquiv.ofBijective_apply ..).trans <|
    (IsIdempotentElem.restrictCorner_apply ..).trans (mapDomainAlgHom_apply ..)

/-- The inverse of `TauCeti.groupAlgebraSubgroupAverageCornerEquiv` sends the image of `x ∈ R[G]`
to `x e_N`. -/
@[simp]
theorem val_groupAlgebraSubgroupAverageCornerEquiv_symm_mapDomain (x : MonoidAlgebra R G) :
    ((groupAlgebraSubgroupAverageCornerEquiv hN f hfs hf).symm (mapDomain f x)).val =
      x * groupAlgebraSubgroupAverage R N := by
  have he := isIdempotentElem_groupAlgebraSubgroupAverage R N
  have : N.Normal := hf ▸ f.normal_ker
  have hc := Subalgebra.mem_center_iff.1 (groupAlgebraSubgroupAverage_mem_center R N) x
  have h : (groupAlgebraSubgroupAverageCornerEquiv hN f hfs hf).symm (mapDomain f x) =
      he.compress x := by
    rw [AlgEquiv.symm_apply_eq, groupAlgebraSubgroupAverageCornerEquiv_apply,
      he.val_compress_of_commute hc.symm]
    rw [mapDomain_mul, mapDomain_groupAlgebraSubgroupAverage hN hf.ge, one_mul]
  rw [h, he.val_compress_of_commute hc.symm, hc]

end CommRing

end TauCeti
