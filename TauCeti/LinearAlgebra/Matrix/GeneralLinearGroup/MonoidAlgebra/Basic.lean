/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Descent of invertible matrices over group rings

A matrix and its inverse involve only finitely many group elements. Thus both descend to the
same finitely generated subgroup, and the descended matrix is still invertible.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- Every invertible matrix over `R[G]` is defined over `R[H]` for some finitely generated
subgroup `H` of `G`. -/
theorem exists_fg_subgroup_map_eq {R G ι : Type*} [Ring R] [Group G] [Fintype ι]
    [DecidableEq ι] (U : GL ι (MonoidAlgebra R G)) :
    ∃ H : Subgroup G, Group.FG H ∧ ∃ V : GL ι (MonoidAlgebra R H),
      Units.map (MonoidAlgebra.mapDomainRingHom R H.subtype).mapMatrix.toMonoidHom V = U := by
  classical
  let entries (M : Matrix ι ι (MonoidAlgebra R G)) :=
    Finset.univ.image fun ij : ι × ι => M ij.1 ij.2
  obtain ⟨H, hH, hs⟩ := MonoidAlgebra.exists_fg_forall_mem_range_mapDomain
    (entries U.val ∪ entries (U⁻¹).val)
  let f := MonoidAlgebra.mapDomainRingHom R H.subtype
  have hcoe (x : MonoidAlgebra R H) : f x = MonoidAlgebra.mapDomain H.subtype x :=
    MonoidAlgebra.mapDomainRingHom_apply ..
  have hf : Function.Injective f := fun x y h ↦
    MonoidAlgebra.mapDomain_injective H.subtype_injective (by rwa [hcoe, hcoe] at h)
  have hmem {x} (hx : x ∈ entries U.val ∪ entries (U⁻¹).val) : x ∈ f.range := by
    obtain ⟨y, hy⟩ := hs x hx
    exact RingHom.mem_range.mpr ⟨y, (hcoe y).trans hy⟩
  refine ⟨H, (Group.fg_iff_subgroup_fg H).mpr hH, ?_⟩
  apply mem_range_unitsMap_mapMatrix_of_injective hf (g := U)
  · exact fun i j => hmem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  · exact fun i j => hmem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))

end Matrix.GeneralLinearGroup
