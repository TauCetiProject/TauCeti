/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The index of an integral lattice in its dual

The restriction results work over any commutative ring. For submodules `M ≤ S`,
`dualMap_inclusion_restrict` identifies the restriction to `M` of the character of a vector
in `M`. If restriction of duals and the pairing on `S` are injective,
`natCard_range_restrict_quotient_comap` identifies `[S : M]` with the index in the pairing
image of `S` of those characters that restrict to the pairing image of `M`.

Let `B` be a nondegenerate bilinear form on a rational vector space `V` and `N` a full
`ℤ`-lattice in `V` on which `B` is integral, so that `N` lies in its dual
`N^# = {x : B x N ⊆ ℤ}`. The index `[N^# : N]` is the absolute value of the Gram determinant
`det B(bᵢ, bⱼ)` of `B` in any `ℤ`-basis `b` of `N`
(`LinearMap.BilinForm.relIndex_dualSubmodule_eq_natAbs_det`). The Gram matrix is that of any
integer-valued form `B'` on `N` whose values cast to those of `B`, such as the integral form of an
integral lattice. No symmetry of `B` is assumed, so
this applies to alternating forms as well as to symmetric ones.

The pairing identifies `N^#` with the integer linear dual of `N`
(`LinearMap.BilinForm.dualSubmoduleEquivDual`), so the basis dual to `b` becomes a basis of `N^#`.
The coordinates of `bⱼ` in that basis are the integers `B(bⱼ, bᵢ)`, and Mathlib's
`Submodule.natAbs_det_basis_change` computes the index as the determinant of this change of basis.
-/

public section

open Module

namespace LinearMap.BilinForm

section Restriction

/-- Restriction of the character of a vector agrees with the smaller pairing. -/
@[simp↓] theorem dualMap_inclusion_restrict {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (B : LinearMap.BilinForm R A) {M S : Submodule R A} (hMS : M ≤ S) (u : M) :
    (Submodule.inclusion hMS).dualMap (B.restrict S (Submodule.inclusion hMS u)) =
      B.restrict M u := (rfl)

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  (B : LinearMap.BilinForm R A) {M S : Submodule R A}

/-- The pairing identifies a submodule index with the corresponding dual image index. -/
theorem natCard_range_restrict_quotient_comap
    (hMS : M ≤ S) (hinj : Function.Injective (Submodule.inclusion hMS).dualMap)
    (hB : Function.Injective (B.restrict S)) :
    Nat.card (HasQuotient.Quotient ↥(B.restrict S).range (self := Submodule.hasQuotient (R := R))
      (((B.restrict M).range.comap (Submodule.inclusion hMS).dualMap).submoduleOf
        (B.restrict S).range)) = Nat.card (S ⧸ M.submoduleOf S) := by
  let g := (B.restrict S).rangeRestrict
  have hginj : Function.Injective g := fun _ _ hxy ↦
    hB (congrArg Subtype.val hxy)
  let eg := LinearEquiv.ofBijective g ⟨hginj, LinearMap.surjective_rangeRestrict _⟩
  have hmap : (M.submoduleOf S).map eg.toLinearMap =
      ((LinearMap.range (B.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (B.restrict S)) := by
    ext ⟨f, hf⟩; simp only [Submodule.mem_map, Submodule.mem_submoduleOf, Submodule.mem_comap]
    refine ⟨fun ⟨x, hxM, hxf⟩ ↦ ⟨⟨x.val, hxM⟩, LinearMap.ext fun y ↦
      LinearMap.congr_fun (congrArg Subtype.val hxf) (Submodule.inclusion hMS y)⟩, ?_⟩
    rintro ⟨⟨u, huM⟩, hu⟩
    refine ⟨⟨u, hMS huM⟩, huM, Subtype.ext (hinj ?_)⟩
    exact (B.dualMap_inclusion_restrict hMS ⟨u, huM⟩).trans hu
  exact (Nat.card_congr
    (Submodule.Quotient.equiv (M.submoduleOf S) _ eg hmap).toEquiv).symm

end Restriction

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)
  (hB : B.Nondegenerate) (N : Submodule ℤ V) [N.IsFullLattice ℚ]

include hB in
/-- **The index of an integral lattice in its dual is its Gram determinant.** Let `B` be
nondegenerate, and let `B'` be an integer-valued form on a full lattice `N` that agrees with `B`
on `N` (so `B` is integral on `N`). Then for every `ℤ`-basis `b` of `N` the index `[N^# : N]` is
the absolute value of the determinant of the integral Gram matrix `B'(bᵢ, bⱼ)`. -/
theorem relIndex_dualSubmodule_eq_natAbs_det (B' : LinearMap.BilinForm ℤ N)
    (hB' : ∀ x y : N, (B' x y : ℚ) = B x y) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ N) :
    N.toAddSubgroup.relIndex (B.dualSubmodule N).toAddSubgroup = (toMatrix b B').det.natAbs := by
  have hN : N ≤ B.dualSubmodule N := fun x hx y hy ↦
    Submodule.mem_one.mpr ⟨B' ⟨x, hx⟩ ⟨y, hy⟩, hB' ⟨x, hx⟩ ⟨y, hy⟩⟩
  -- The basis of the dual lattice dual to `b`, and the basis `b` of `N` seen inside it.
  let bD : Basis ι ℤ (B.dualSubmodule N) := b.dualBasis.map (B.dualSubmoduleEquivDual hB N).symm
  let bN : Basis ι ℤ (N.submoduleOf (B.dualSubmodule N)) :=
    b.map (Submodule.submoduleOfEquivOfLe hN).symm
  have := Module.Free.of_basis bD
  have := Module.Finite.of_basis bD
  -- The coordinates of `bⱼ` in the dual basis are the pairings `B(bⱼ, bᵢ) = B'(bⱼ, bᵢ)`.
  have hmat : bD.toMatrix ((↑) ∘ bN) = (toMatrix b B').transpose := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    simpa [bD, bN, Basis.toMatrix_apply, toMatrix_apply, Basis.map_repr,
      Submodule.submoduleOfEquivOfLe, hB'] using
      B.dualSubmodulePairing_spec (R := ℤ) ⟨b j, hN (b j).property⟩ (b i)
  rw [← Submodule.natCard_quotient_submoduleOf]
  refine (Submodule.natAbs_det_basis_change bD _ bN).symm.trans ?_
  rw [Basis.det_apply, hmat, Matrix.det_transpose]

end LinearMap.BilinForm
