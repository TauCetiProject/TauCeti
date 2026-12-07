/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Strong approximation over the profinite integers

Integral determinant-one matrices are dense in the special linear group over the profinite
integers, in every finite matrix size. Membership in the closure of any set of such matrices
can be tested at each positive finite level. The proof uses surjectivity of integral reduction
and compactness of the special linear group, with the existing carrier `Additive TauCeti.zHat`.

Inside the general linear group, the closure of the integral special linear group is exactly
the kernel of the determinant. More generally, for an open subgroup `H`, its intersection with
that kernel is the closure of its integral preimage. Thus the integral preimage determines the
determinant-one part of `H`, and has the same images at every finite level. This is useful when
passing between open adelic subgroups and integral congruence subgroups.
-/

public section

open Topology Matrix

namespace Matrix.SpecialLinearGroup

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closure in the special linear group over the profinite integers is detected at each positive
finite level. A separate element of `s` may realize the required reduction at each level. -/
theorem mem_closure_iff_forall_map_toZMod_mem (g : SpecialLinearGroup ι (Additive TauCeti.zHat.{u}))
    (s : Set (SpecialLinearGroup ι (Additive TauCeti.zHat.{u}))) :
    g ∈ closure s ↔ ∀ n : ℕ+, map (TauCeti.zHat.toZMod n) g ∈
      map (TauCeti.zHat.toZMod n) '' s := by
  constructor
  · intro hg n
    have h := map_mem_closure
      ((TauCeti.zHat.continuous_toZMod n).specialLinearGroup_map) hg
      (fun x hx ↦ Set.mem_image_of_mem _ hx)
    rwa [(isClosed_discrete _).closure_eq] at h
  · intro hg
    let t (n : ℕ+) := closure s ∩
      {x | map (TauCeti.zHat.toZMod n) x = map (TauCeti.zHat.toZMod n) g}
    have htcl (n : ℕ+) : IsClosed (t n) :=
      isClosed_closure.inter (isClosed_eq
        ((TauCeti.zHat.continuous_toZMod n).specialLinearGroup_map) continuous_const)
    have htne (n : ℕ+) : (t n).Nonempty := by
      obtain ⟨x, hx, hxn⟩ := hg n
      exact ⟨x, subset_closure hx, hxn⟩
    have hmono {m n : ℕ+} (hmn : (m : ℕ) ∣ n) : t n ⊆ t m := by
      rintro x ⟨hx, hxn⟩
      refine ⟨hx, ?_⟩
      have h := congrArg (map (ZMod.castHom hmn (ZMod m))) hxn
      simpa only [Set.mem_ofPred_eq, ← MonoidHom.comp_apply, map_comp_map,
        TauCeti.zHat.castHom_comp_toZMod] using h
    have hdir : Directed (· ⊇ ·) t := fun m n ↦
      ⟨m * n, hmono (Dvd.intro _ (PNat.mul_coe m n).symm),
        hmono (Dvd.intro_left _ (PNat.mul_coe m n).symm)⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t hdir htne (fun n ↦ (htcl n).isCompact) htcl
    have hxg : x = g := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      apply TauCeti.zHat.ext_of_toZMod
      intro n
      exact congrArg (fun y : SpecialLinearGroup ι (ZMod n) ↦ y i j)
        (Set.mem_iInter.mp hx n).2
    exact hxg ▸ (Set.mem_iInter.mp hx 1).1

/-- Integral determinant-one matrices are dense in the special linear group over the profinite
integers. This holds for every finite matrix size, including the empty one. -/
theorem denseRange_map_intCast_zHat :
    DenseRange (map (n := ι) (Int.castRingHom (Additive TauCeti.zHat.{u}))) := by
  intro g
  apply (mem_closure_iff_forall_map_toZMod_mem g _).2
  intro n
  obtain ⟨γ, hγ⟩ := map_intCast_zmod_surjective (d := (n : ℕ))
    (map (TauCeti.zHat.toZMod n) g)
  refine ⟨map (Int.castRingHom _) γ, ⟨γ, rfl⟩, ?_⟩
  ext i j
  simpa only [map_apply_coe, Matrix.map_apply, Int.coe_castRingHom, map_intCast] using
    congrArg (fun y : SpecialLinearGroup ι (ZMod n) ↦ y i j) hγ

/-- The closure of the integral special linear group inside the general linear group over the
profinite integers is the determinant-one subgroup. -/
theorem topologicalClosure_range_mapGL_zHat :
    (mapGL (n := ι) (R := ℤ) (Additive TauCeti.zHat.{u})).range.topologicalClosure =
      (GeneralLinearGroup.det : GL ι (Additive TauCeti.zHat.{u}) →*
        (Additive TauCeti.zHat.{u})ˣ).ker := by
  have h := (toGL (n := ι) (R := Additive TauCeti.zHat.{u})).map_topologicalClosure
    continuous_toGL (map (Int.castRingHom _)).range
    (isClosed_closure.isCompact)
  have hd : (map (n := ι) (Int.castRingHom (Additive TauCeti.zHat.{u}))).range.topologicalClosure =
      ⊤ := by
    apply SetLike.coe_injective
    exact denseRange_map_intCast_zHat.closure_range
  rw [hd, Subgroup.map_top, range_toGL_eq_ker_det] at h
  simpa only [← MonoidHom.range_comp, mapGL, algebraMap_int_eq] using h.symm

end Matrix.SpecialLinearGroup

namespace OpenSubgroup

open Matrix.SpecialLinearGroup

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant-one part of an open subgroup of the general linear group over the profinite
integers is the closure of the image of its integral preimage. -/
theorem topologicalClosure_map_comap_mapGL_zHat
    (H : OpenSubgroup (GL ι (Additive TauCeti.zHat.{u}))) :
    ((H.toSubgroup.comap (mapGL (R := ℤ) (Additive TauCeti.zHat.{u}))).map
      (mapGL (Additive TauCeti.zHat.{u}))).topologicalClosure =
      H.toSubgroup ⊓ (GeneralLinearGroup.det : GL ι (Additive TauCeti.zHat.{u}) →*
        (Additive TauCeti.zHat.{u})ˣ).ker := by
  rw [Subgroup.map_comap_eq, inf_comm, ← topologicalClosure_range_mapGL_zHat]
  apply SetLike.coe_injective
  apply le_antisymm
  · exact closure_minimal
      (fun _ hx ↦ ⟨hx.1, subset_closure hx.2⟩)
      (H.isClosed.inter isClosed_closure)
  · exact H.isOpen.inter_closure

/-- At every positive finite level, the integral preimage of an open adelic subgroup has the
same image as its determinant-one part. No assumption that the determinant image is full is
needed. -/
theorem map_comap_mapGL_zHat_eq_map_inf_ker_det
    (H : OpenSubgroup (GL ι (Additive TauCeti.zHat.{u}))) (n : ℕ+) :
    (H.toSubgroup.comap (mapGL (R := ℤ) (Additive TauCeti.zHat.{u}))).map
        (mapGL (ZMod n)) =
      (H.toSubgroup ⊓ (GeneralLinearGroup.det : GL ι (Additive TauCeti.zHat.{u}) →*
        (Additive TauCeti.zHat.{u})ˣ).ker).map
        (GeneralLinearGroup.map (TauCeti.zHat.toZMod n)) := by
  have h := (GeneralLinearGroup.map (n := ι) (TauCeti.zHat.toZMod n)).map_topologicalClosure
    ((TauCeti.zHat.continuous_toZMod n).generalLinearGroup_map)
    ((H.toSubgroup.comap (mapGL (R := ℤ) (Additive TauCeti.zHat.{u}))).map
      (mapGL (Additive TauCeti.zHat.{u}))) isClosed_closure.isCompact
  rw [H.topologicalClosure_map_comap_mapGL_zHat,
    (isClosed_discrete _).subgroup_topologicalClosure_eq] at h
  simpa only [Subgroup.map_map, map_comp_mapGL_int] using h.symm

/-- Two open adelic subgroups have the same integral preimage exactly when their
determinant-one parts agree. Their determinant images, and hence the subgroups themselves,
may still differ. -/
theorem comap_mapGL_zHat_eq_iff_inf_ker_det_eq
    (H K : OpenSubgroup (GL ι (Additive TauCeti.zHat.{u}))) :
    H.toSubgroup.comap (mapGL (R := ℤ) (Additive TauCeti.zHat.{u})) =
        K.toSubgroup.comap (mapGL (Additive TauCeti.zHat.{u})) ↔
      H.toSubgroup ⊓ (GeneralLinearGroup.det : GL ι (Additive TauCeti.zHat.{u}) →*
          (Additive TauCeti.zHat.{u})ˣ).ker =
        K.toSubgroup ⊓ (GeneralLinearGroup.det : GL ι (Additive TauCeti.zHat.{u}) →*
          (Additive TauCeti.zHat.{u})ˣ).ker := by
  constructor
  · intro h
    rw [← H.topologicalClosure_map_comap_mapGL_zHat,
      ← K.topologicalClosure_map_comap_mapGL_zHat, h]
  · intro h
    ext γ
    have hdet : mapGL (Additive TauCeti.zHat.{u}) γ ∈
        (GeneralLinearGroup.det : GL ι (Additive TauCeti.zHat.{u}) →*
          (Additive TauCeti.zHat.{u})ˣ).ker := by
      simp [MonoidHom.mem_ker]
    have hm := SetLike.ext_iff.mp h (mapGL (Additive TauCeti.zHat.{u}) γ)
    simpa only [Subgroup.mem_inf, hdet, and_true, Subgroup.mem_comap] using hm

end OpenSubgroup
