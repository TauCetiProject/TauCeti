/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Integrality
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Aut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.ReflectionSubgroup

/-!
# Affine transformations with linear part in a coset of the Weyl group

Let `g` be a based automorphism of a finite crystallographic root pairing over an ordered field,
with weight space `V` and Weyl group `W`. This file studies the affine transformations
`y ↦ u g y + a` of `V` with `u ∈ W`. Let `ν` be a dominant weight, `J` the set of simple roots
orthogonal to `ν` and `V_J` its span.

If such a transformation translates some point by `ν`, and its linear part fixes `ν`, then `g` fixes
`ν` and `a - ν` lies in the subgroup `ℤΦ + (1 - g) V + V_J`
(`RootPairing.displacementSubgroup`). Conversely, if `g` fixes `ν`, there is one element `u` of the
stabilizer of `ν` in `W` for which `y ↦ u g y + a` has a fixed point for every
`a ∈ (1 - g) V + V_J`: one takes `u` such that `u g` has no nonzero fixed vector in `V_J`.

The first statement holds more generally over any ordered domain of characteristic zero.

## Main results

* `RootPairing.Base.sub_mem_displacementSubgroup_of_smul_smul_add_eq`: the condition on `a`.
* `RootPairing.Base.exists_smul_eq_forall_exists_smul_smul_add_eq`: the existence of fixed points.

## References

* X. He, S. Nie, *On the acceptable elements*, Int. Math. Res. Not. 2018, §2.
-/

public section

open Function Set Submodule TauCeti

namespace RootPairing.Base

section Domain

variable {ι R M N : Type*} [Finite ι] [CommRing R] [IsDomain R] [CharZero R] [PartialOrder R]
  [IsOrderedAddMonoid R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] {b : P.Base} {g : P.Aut} {ν : M}

/-- Let `g` be a based automorphism and `ν` dominant. If the affine transformation
`y ↦ u g y + a`, with `u` in the Weyl group, translates some `y` by `ν` and its linear part fixes
`ν`, then `g` fixes `ν` and `a - ν` lies in `ℤΦ + (1 - g) V + ∑ R αⱼ`, for the simple roots `αⱼ`
orthogonal to `ν`. -/
theorem sub_mem_displacementSubgroup_of_smul_smul_add_eq (hg : g ∈ b.basedAut)
    (hν : ν ∈ dominantChamber P b) {u : P.weylGroup} (hu : u • g • ν = ν) {a y : M}
    (hy : u • g • y + a = y + ν) :
    g • ν = ν ∧ a - ν ∈ P.displacementSubgroup g (Subtype.val '' P.wallIndices b ν) := by
  have := b.isReduced
  have hgdom : g • ν ∈ dominantChamber P b := by
    have h := Set.smul_mem_smul_set (a := g) hν
    rwa [smul_dominantChamber, map_eq_of_mem_basedAut hg] at h
  have hgν : g • ν = ν :=
    (smul_eq_self_of_smul_mem_dominantChamber P b u hgdom (hu.symm ▸ hν)).symm.trans hu
  refine ⟨hgν, ?_⟩
  rw [hgν] at hu
  have hmem := weylGroup.smul_sub_mem_span_of_mem_closure_ofIdx
    ((mem_closure_ofIdx_wallIndices_iff hν).mpr hu) (g • y)
  have h : a - ν = (y - g • y) - (u • g • y - g • y) := by
    rw [sub_sub_sub_cancel_right, sub_eq_sub_iff_add_eq_add, add_comm, hy]
  rw [h]
  exact sub_mem (sub_smul_mem_displacementSubgroup y) (mem_displacementSubgroup_of_mem_span hmem)

end Domain

variable {ι K M N : Type*} [Finite ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}
  [P.IsCrystallographic] {b : P.Base} {g : P.Aut} {ν : M}

/-- Let the based automorphism `g` fix the dominant vector `ν`, and let `V_J` be the span of the
simple roots orthogonal to `ν`. There is an element `u` of the stabilizer of `ν` in the Weyl group
such that for every `a ∈ (1 - g) V + V_J` the affine transformation `y ↦ u g y + a` has a fixed
point. -/
theorem exists_smul_eq_forall_exists_smul_smul_add_eq (hg : g ∈ b.basedAut)
    (hν : ν ∈ dominantChamber P b) (hgν : g • ν = ν) :
    ∃ u : P.weylGroup, u • ν = ν ∧ ∀ e, ∀ s ∈ span K (P.root '' (Subtype.val '' P.wallIndices b ν)),
      ∃ y, u • g • y + ((e - g • e) + s) = y := by
  obtain ⟨u, hu, hell⟩ :=
    P.exists_mem_closure_ofIdx_forall_eq_zero_of_smul_smul_eq_self
      (Subtype.val '' P.wallIndices b ν) g
  have := b.isReduced
  refine ⟨u, (mem_closure_ofIdx_wallIndices_iff hν).mp hu, fun e s hs ↦ ?_⟩
  set V := span K (P.root '' (Subtype.val '' P.wallIndices b ν))
  have hgV {t : M} (ht : t ∈ V) : g • t ∈ V := by
    refine (span_le (p := V.comap (DistribSMul.toLinearMap K M g))).mpr ?_ ht
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, mem_comap, DistribSMul.toLinearMap_apply]
    exact subset_span ⟨_, (indexEquiv_mem_image_val_wallIndices_iff
      (mem_basedAut_iff_forall_mem_support.mp hg) hgν i).mpr hi,
      Equiv.root_indexEquiv_eq_smul _ i g⟩
  have hdisp (y : M) : u • y - y ∈ V := weylGroup.smul_sub_mem_span_of_mem_closure_ofIdx hu y
  -- The map `t ↦ t - u g t` is injective, hence surjective, on `V_J`.
  let T : V →ₗ[K] V := (LinearMap.id - DistribSMul.toLinearMap K M u ∘ₗ
    DistribSMul.toLinearMap K M g).restrict (p := V) (q := V) fun t ht ↦ by
      have h := add_mem (hdisp (g • t)) (hgV ht)
      rw [sub_add_cancel] at h
      exact sub_mem ht h
  have hT (t : V) : (T t : M) = t - u • g • (t : M) := by simp [T]
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K ((toFinite _).image _)
  have hinj : Injective T := (injective_iff_map_eq_zero T).mpr fun t ht ↦
    Subtype.ext (hell t t.property (sub_eq_zero.mp ((hT t).symm.trans congr($ht))).symm)
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.mp hinj
    ⟨s + (u • g • e - g • e), add_mem hs (hdisp _)⟩
  refine ⟨e + t, ?_⟩
  have ht' : (t : M) - u • g • (t : M) = s + (u • g • e - g • e) := (hT t).symm.trans congr($ht)
  rw [smul_add, smul_add]
  linear_combination (norm := abel) -ht'

end RootPairing.Base
