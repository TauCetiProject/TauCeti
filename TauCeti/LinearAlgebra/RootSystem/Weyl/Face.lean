/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism

/-!
# The faces of the closed dominant chamber

Let `b` be a base of a root pairing over a commutative ring with a partial order compatible with
addition. The closed dominant chamber
`C = {x | ⟨x, αᵢ^∨⟩ ≥ 0 for every simple root αᵢ}` (`RootPairing.dominantChamber`) is cut into
its **open faces** by the set of simple walls through a point: two dominant weights `x` and `y`
lie in the same open face when `RootPairing.wallIndices b x = RootPairing.wallIndices b y`, that
is, when the same simple coroots vanish on them. This file shows that this face decides both
which roots vanish at a dominant weight and its stabilizer in the Weyl group.

* **Which roots vanish on a face.** For dominant `x`, a coroot `β^∨` vanishes on `x` exactly when
  it lies in the span of the simple coroots of the walls through `x`
  (`TauCeti.coroot'_eq_zero_iff_coroot_mem_span_wallIndices`). Indeed `±β^∨` is a nonnegative
  integer combination of simple coroots, each nonnegative on `x`, so the pairing vanishes only
  when every simple coroot that occurs vanishes on `x`. Dually, the roots vanishing on a dominant
  coweight are those of the Levi subgroup of the simple roots vanishing on it
  (`TauCeti.root'_eq_zero_iff_mem_leviRoots`). Consequently the vanishing pattern of all
  the roots at `x` is read off from its face: every root vanishing on `x` vanishes on `y` exactly
  when every wall through `x` passes through `y`
  (`TauCeti.wallIndices_subset_wallIndices_iff`). Here `y` need not be dominant.
* **Stabilizers.** A reflection `s_β` fixes a weight exactly when `β^∨` vanishes on it
  (`TauCeti.ofIdx_smul_eq_self_iff`), so the walls through any `x` pass through every weight fixed
  by the stabilizer of `x` (`TauCeti.wallIndices_subset_of_stabilizer_le`). The Weyl stabilizer of
  a dominant `x` is the standard parabolic subgroup of the walls through `x`
  (`RootPairing.parabolic_wallIndices_eq_stabilizer`), so stabilizers are ordered like faces: for
  dominant `x` and any `y`,

  `W_x ≤ W_y ↔ wallIndices x ⊆ wallIndices y ↔ (∀ β, ⟨x, β^∨⟩ = 0 → ⟨y, β^∨⟩ = 0)`

  (`TauCeti.stabilizer_le_stabilizer_iff_wallIndices_subset`,
  `TauCeti.stabilizer_le_stabilizer_iff_forall_coroot'_eq_zero`), and two dominant weights have
  the same stabilizer exactly when they lie in the same open face
  (`TauCeti.stabilizer_eq_stabilizer_iff_wallIndices_eq`).
* **Every face occurs.** Over a field with `0 ≤ 1`, every set of simple roots is the set of walls
  through some dominant weight (`TauCeti.exists_mem_dominantChamber_wallIndices_eq`), so the open
  faces are indexed by the subsets of the simple roots, and the stabilizers of dominant weights are
  exactly the standard parabolic subgroups (`RootPairing.image_stabilizer_dominantChamber`).

When the ring is a domain and its order is linear, every Weyl orbit meets the closed dominant
chamber in exactly one point (`TauCeti.existsUnique_mem_orbit_inter_dominantChamber`), so the
stabilizer of an arbitrary weight is conjugate to the stabilizer of the face containing its
dominant representative. Conjugate
stabilizers can come from different faces: in type `A₂` the two walls of the chamber have
conjugate stabilizers, as the two simple reflections are conjugate. So the faces classify the
stabilizers themselves, while the stabilizer types, their conjugacy classes, are a coarser
invariant.

These are the Weyl-group counterparts of the comparison of adjoint stabilizers of a compact Lie
group by vanishing roots in `TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType`.

## Main results

* `TauCeti.wallIndices_subset_of_stabilizer_le`: the walls through `x` pass through every weight
  fixed by the stabilizer of `x`.
* `TauCeti.coroot'_eq_zero_iff_coroot_mem_span_wallIndices`: on a dominant weight, the coroots
  that vanish are those in the span of the simple coroots of its walls.
* `TauCeti.root'_eq_zero_iff_mem_leviRoots`: on a dominant coweight, the roots that vanish are
  those of the Levi subgroup of the simple roots that vanish.
* `TauCeti.wallIndices_subset_wallIndices_iff`: the walls through a dominant weight determine
  the roots vanishing there.
* `TauCeti.stabilizer_le_stabilizer_iff_wallIndices_subset`,
  `TauCeti.stabilizer_eq_stabilizer_iff_wallIndices_eq`: Weyl stabilizers of dominant weights are
  compared by their faces.
* `TauCeti.exists_mem_dominantChamber_wallIndices_eq`,
  `RootPairing.image_stabilizer_dominantChamber`: every face is nonempty, and the stabilizers of
  dominant weights are the standard parabolic subgroups.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter V, §1 and §3 (facets of a
  chamber and their stabilizers).
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.12.
-/

public section

namespace TauCeti

open RootPairing Set Submodule

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x} [AddCommGroup M] [AddCommGroup N]

section CommRing

variable [CommRing R] [Module R M] [Module R N] {P : _root_.RootPairing ι R M N} {b : P.Base}
  {x y : M}

/-! ### Walls and the coroots vanishing on a face -/

/-- If the stabilizer of `x` in the Weyl group fixes `y`, every simple wall through `x` passes
through `y`. -/
theorem wallIndices_subset_of_stabilizer_le [NeZero (2 : R)] [NoZeroDivisors R]
    (h : MulAction.stabilizer P.weylGroup x ≤ MulAction.stabilizer P.weylGroup y) :
    P.wallIndices b x ⊆ P.wallIndices b y := fun i hi ↦ by
  have hy := h (ofIdx_smul_eq_self_iff.mpr (mem_wallIndices.mp hi))
  exact mem_wallIndices.mpr (ofIdx_smul_eq_self_iff.mp hy)

/-- A coroot in the span of the simple coroots of the walls through `x` vanishes on `x`. -/
theorem coroot'_eq_zero_of_coroot_mem_span_wallIndices {i : ι}
    (h : P.coroot i ∈ span R ((fun j : b.support ↦ P.coroot j) '' P.wallIndices b x)) :
    P.coroot' i x = 0 := by
  have hle : span R ((fun j : b.support ↦ P.coroot j) '' P.wallIndices b x) ≤
      LinearMap.ker (P.toLinearMap x) := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← LinearMap.flip_apply]
    exact mem_wallIndices.mp hj
  exact hle h

/-- **The coroots vanishing on a face.** A coroot vanishes on a dominant weight `x` exactly when it
lies in the span of the simple coroots of the walls through `x`. -/
theorem coroot'_eq_zero_iff_coroot_mem_span_wallIndices [PartialOrder R] [IsOrderedAddMonoid R]
    (hx : x ∈ dominantChamber P b) (i : ι) :
    P.coroot' i x = 0 ↔
      P.coroot i ∈ span R ((fun j : b.support ↦ P.coroot j) '' P.wallIndices b x) := by
  refine ⟨fun h ↦ ?_, coroot'_eq_zero_of_coroot_mem_span_wallIndices⟩
  let y := (P.toLinearMap x).domRestrict (P.corootSpan R)
  have hy (j : ι) : y (P.corootSpanMem R j) = P.coroot' j x :=
    (LinearMap.flip_apply _ _ _).symm
  have hdom (j : b.support) : 0 ≤ y (b.corootSpanBasis j) := by
    rw [Base.corootSpanBasis_apply, hy]
    exact (mem_dominantChamber P b x).mp hx j j.property
  have hw : {j | y (b.corootSpanBasis j) = 0} = P.wallIndices b x := by
    ext j
    rw [mem_ofPred, Base.corootSpanBasis_apply, hy, mem_wallIndices]
  have hi : P.corootSpanMem R i ∈ span R (b.corootSpanBasis '' P.wallIndices b x) := by
    rw [← hw, ← b.span_corootSpanMem_eq_of_nonneg R y hdom]
    exact subset_span ⟨i, (hy i).trans h, rfl⟩
  simpa only [image_image, Base.corootSpanBasis_apply, Submodule.coe_subtype,
    RootPairing.corootSpanMem] using apply_mem_span_image_of_mem_span (P.corootSpan R).subtype hi

/-- **The roots vanishing on a dominant coweight** `x` are those of the Levi subgroup of the simple
roots vanishing on `x`. -/
theorem root'_eq_zero_iff_mem_leviRoots [PartialOrder R] [IsOrderedAddMonoid R]
    {x : N} (hx : x ∈ dominantChamber P.flip b.flip) (i : ι) :
    P.root' i x = 0 ↔ i ∈ leviRoots P b {j | P.root' j x = 0} := by
  -- `P.flip.coroot` is `P.root` and `b.flip.support` is `b.support`, by definition.
  have hw : P.flip.wallIndices b.flip x = {j : b.flip.support | P.root' j x = 0} :=
    Set.ext fun _ ↦ mem_wallIndices
  have h := coroot'_eq_zero_iff_coroot_mem_span_wallIndices hx i
  rw [hw] at h
  rw [mem_leviRoots, image_image]
  exact h

/-- An automorphism fixing the dominant coweight `y` permutes the roots which vanish on
`y`. -/
theorem indexEquiv_mem_leviRoots_iff_of_coweightEquiv_symm_eq [PartialOrder R]
    [IsOrderedAddMonoid R] {δ : P.Aut} {y : N} (hy : y ∈ dominantChamber P.flip b.flip)
    (hδy : δ.coweightEquiv.symm y = y) (i : ι) :
    δ.indexEquiv i ∈ leviRoots P b {j | P.root' j y = 0} ↔
      i ∈ leviRoots P b {j | P.root' j y = 0} := by
  rw [← root'_eq_zero_iff_mem_leviRoots hy, ← root'_eq_zero_iff_mem_leviRoots hy]
  have h := Equiv.root'_coweightEquiv_symm_apply δ (δ.indexEquiv i) y
  rw [hδy, _root_.Equiv.symm_apply_apply] at h
  rw [h]

/-- **The walls through a dominant weight determine the roots vanishing there.** For dominant `x`
and any weight `y`, every coroot vanishing on `x` vanishes on `y` exactly when every simple wall
through `x` passes through `y`. -/
theorem wallIndices_subset_wallIndices_iff [PartialOrder R] [IsOrderedAddMonoid R]
    (hx : x ∈ dominantChamber P b) :
    P.wallIndices b x ⊆ P.wallIndices b y ↔ ∀ i, P.coroot' i x = 0 → P.coroot' i y = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ mem_wallIndices.mpr (h j (mem_wallIndices.mp hj))⟩
  refine coroot'_eq_zero_of_coroot_mem_span_wallIndices (b := b) ?_
  exact span_mono (image_mono h) ((coroot'_eq_zero_iff_coroot_mem_span_wallIndices hx i).mp hi)

/-! ### Stabilizers of faces -/

section Ordered

variable [CharZero R] [IsDomain R] [PartialOrder R] [IsOrderedAddMonoid R] [Finite ι]
  [P.IsCrystallographic] [P.IsReduced]

/-- **Weyl stabilizers are ordered like faces.** For a dominant weight `x` and any weight `y`, the
stabilizer of `x` fixes `y` exactly when every simple wall through `x` passes through `y`. -/
theorem stabilizer_le_stabilizer_iff_wallIndices_subset (hx : x ∈ dominantChamber P b) :
    MulAction.stabilizer P.weylGroup x ≤ MulAction.stabilizer P.weylGroup y ↔
      P.wallIndices b x ⊆ P.wallIndices b y := by
  refine ⟨wallIndices_subset_of_stabilizer_le, fun h ↦ ?_⟩
  rw [← P.parabolic_wallIndices_eq_stabilizer b hx]
  exact ((weylCoxeterSystem P b).parabolic_mono h).trans
    (P.parabolic_wallIndices_le_stabilizer b y)

/-- For a dominant weight `x` and any weight `y`, the stabilizer of `x` in the Weyl group fixes `y`
exactly when every root vanishing on `x` vanishes on `y`. -/
theorem stabilizer_le_stabilizer_iff_forall_coroot'_eq_zero (hx : x ∈ dominantChamber P b) :
    MulAction.stabilizer P.weylGroup x ≤ MulAction.stabilizer P.weylGroup y ↔
      ∀ i, P.coroot' i x = 0 → P.coroot' i y = 0 := by
  rw [stabilizer_le_stabilizer_iff_wallIndices_subset hx, wallIndices_subset_wallIndices_iff hx]

/-- **Two dominant weights have the same Weyl stabilizer exactly when they lie in the same open
face** of the closed dominant chamber, that is, on the same simple walls. -/
theorem stabilizer_eq_stabilizer_iff_wallIndices_eq (hx : x ∈ dominantChamber P b)
    (hy : y ∈ dominantChamber P b) :
    MulAction.stabilizer P.weylGroup x = MulAction.stabilizer P.weylGroup y ↔
      P.wallIndices b x = P.wallIndices b y := by
  rw [le_antisymm_iff, stabilizer_le_stabilizer_iff_wallIndices_subset hx,
    stabilizer_le_stabilizer_iff_wallIndices_subset hy, Set.Subset.antisymm_iff]

end Ordered

end CommRing

/-! ### Every face occurs -/

section Field

variable [Field R] [Module R M] [Module R N] {P : _root_.RootPairing ι R M N} {b : P.Base}

/-- **Every open face of the closed dominant chamber is nonempty**: every set of simple roots is
the set of walls through some dominant weight. -/
theorem exists_mem_dominantChamber_wallIndices_eq [Preorder R] [ZeroLEOneClass R]
    (S : Set b.support) : ∃ x ∈ dominantChamber P b, P.wallIndices b x = S := by
  classical
  -- Prescribe the value `0` on the simple coroots of `S` and `1` on the others.
  obtain ⟨x, hx⟩ := b.flip.exists_forall_root'_eq
    fun j ↦ if h : j ∈ b.support then (if (⟨j, h⟩ : b.support) ∈ S then 0 else 1) else 0
  have hx' : ∀ j : b.support, P.coroot' j x = if j ∈ S then 0 else 1 := fun j ↦ by
    have h := hx j (by simp)
    simpa only [j.property, ↓reduceDIte, root', flip_toLinearMap, flip_root,
      LinearMap.flip_apply] using h
  refine ⟨x, (mem_dominantChamber P b x).mpr fun j hj ↦ ?_, Set.ext fun j ↦ ?_⟩
  · rw [hx' ⟨j, hj⟩]
    split_ifs <;> simp
  · rw [mem_wallIndices, hx' j]
    split_ifs with hj <;> simp [hj]

variable (P b) [CharZero R] [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R] [Finite ι]
  [P.IsCrystallographic] [P.IsReduced]

/-- **The stabilizers of dominant weights are the standard parabolic subgroups**, the one of a
dominant weight being generated by the reflections in the walls through it. -/
theorem _root_.RootPairing.image_stabilizer_dominantChamber :
    (MulAction.stabilizer P.weylGroup) '' dominantChamber P b =
      range (weylCoxeterSystem P b).parabolic := by
  ext H
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨P.wallIndices b x, P.parabolic_wallIndices_eq_stabilizer b hx⟩
  · rintro ⟨S, rfl⟩
    obtain ⟨x, hx, hS⟩ := exists_mem_dominantChamber_wallIndices_eq S
    exact ⟨x, hx, hS ▸ (P.parabolic_wallIndices_eq_stabilizer b hx).symm⟩

end Field

end TauCeti
