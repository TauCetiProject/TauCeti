/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Schur
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Equivariant
import TauCeti.Algebra.AlgebraicGroup.Solvable.Tangent
import TauCeti.Algebra.AlgebraicGroup.UnitGroup.StandardComodule

/-!
# Borel subgroups of the unit group of an algebra

Let `C` be a finite-dimensional algebra over a field `k` of characteristic zero, and let `GL₁(C)` be
its affine group of units. If `C` is semisimple, then `GL₁(C)` is a product of groups `GL_m(D)` for
division algebras `D`, and it is quasi-split, that is, it has a Borel subgroup over `k`, only if all
the `D` are commutative. This file proves this in a form that does not use the decomposition: for an
idempotent `e` for which `C e` is a simple left ideal, the algebra `e C e` is commutative
(`TauCeti.UnitGroup.commute_mul_mul_of_isBorel`). For the endomorphism ring of a direct sum of
simple objects of a preadditive category with kernels, it says that the endomorphism rings of the
summands are commutative
(`TauCeti.UnitGroup.comp_comm_of_isBorel`).

For the proof, let `B` be a Borel subgroup and let `W` be the space of the vectors of `C e` that the
derived algebra of `Lie B` kills. It is not zero by Lie's theorem. The operators of `Lie B` commute
on `W`, so all left multiplications by elements of `C` that preserve `W` commute on `W`
(`TauCeti.HopfIdeal.IsParabolic.differential_comm_of_mapsTo`). Right multiplication by `e C e`
preserves `W`. If `x ∈ W` and `c x = e`, then the left multiplication by `x (e a e) c` therefore
preserves `W`, and these operators for `a` and `b` commute at `x` only if `e a e` and `e b e`
commute.

For a division algebra the converse and the uniqueness of the Borel subgroup are in
`TauCeti.Algebra.AlgebraicGroup.UnitGroup.DivisionAlgebra.Parabolic`.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §§4 and 6.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 and 20.
-/

public section

open CategoryTheory Limits

namespace TauCeti.UnitGroup

universe u v w

variable {k C : Type u} [Field k] [CharZero k] [Ring C] [Algebra k C] [Module.Finite k C]
  {I : HopfIdeal k (coordinateHopfAlgebra k C)}

attribute [local instance] standardComodule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **A Borel subgroup makes the minimal corners commutative.** Let `C` be a finite-dimensional
algebra over a field `k` of characteristic zero, and let `e` be an idempotent of `C` such that every
nonzero element of the left ideal `C e` generates it; that is, `e = 0` or `C e` is a simple left
ideal. If the unit group of `C` has a Borel subgroup over `k`, then the algebra `e C e` is
commutative. -/
theorem commute_mul_mul_of_isBorel (hI : HopfIdeal.IsBorel k (coordinateHopfAlgebra k C) I) {e : C}
    (he : IsIdempotentElem e) (he' : ∀ x, x * e = x → x ≠ 0 → ∃ c, c * x = e) (a b : C) :
    Commute (e * a * e) (e * b * e) := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  let H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k C)
  let ρ := Comodule.differential (R := k) (H := coordinateHopfAlgebra k C) (M := C)
  let L := I.lieSubalgebra (B := k)
  have hρ (d) (x y : C) : ρ d (x * y) = ρ d x * y := by
    rw [differential_standardComodule d (x * y), differential_standardComodule d x, mul_assoc]
  -- `W` consists of the vectors of `C e` that `[Lie B, Lie B]` kills.
  let W : Submodule k C :=
    { carrier := {v | v * e = v ∧ ∀ x ∈ L, ∀ y ∈ L, ρ ⁅x, y⁆ v = 0}
      add_mem' := fun {v w} hv hw ↦ ⟨by rw [add_mul, hv.1, hw.1], fun x hx y hy ↦ by
        rw [map_add, hv.2 x hx y hy, hw.2 x hx y hy, add_zero]⟩
      zero_mem' := ⟨zero_mul e, fun _ _ _ _ ↦ map_zero _⟩
      smul_mem' := fun r v hv ↦ ⟨by rw [smul_mul_assoc, hv.1], fun x hx y hy ↦ by
        rw [map_smul, hv.2 x hx y hy, smul_zero]⟩ }
  have hswap (x y) (v : C) : ρ x (ρ y v) = ρ y (ρ x v) + ρ ⁅x, y⁆ v := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    simp
  have hWL : ∀ z ∈ L, ∀ v ∈ W, ρ z v ∈ W := fun z hz v hv ↦
    ⟨by rw [← hρ, hv.1], fun x hx y hy ↦ by
      rw [hswap, hv.2 x hx y hy, map_zero, zero_add, hv.2 _ (L.lie_mem hx hy) z hz]⟩
  -- Lie's theorem for `C e` gives a nonzero `x ∈ W`. Choose `c` with `c x = e`.
  have hV {v : C} : v ∈ LinearMap.eqLocus (LinearMap.mulRight k e) .id ↔ v * e = v := by simp
  obtain ⟨x, hxe, hx0, hx⟩ :=
    hI.isBorelCandidate.geometricallySolvable.exists_ne_zero_forall_differential_lie_eq_zero
      (H := H) (V := LinearMap.eqLocus (LinearMap.mulRight k e) .id)
      ((Submodule.ne_bot_iff _).mpr ⟨e, hV.mpr he.eq, he0⟩) fun z _ v hv ↦ by
        rw [hV, ← hρ, hV.mp hv]
  rw [hV] at hxe
  have hxW : x ∈ W := ⟨hxe, hx⟩
  obtain ⟨c, hc⟩ := he' x hxe hx0
  -- Left multiplication by `x (e y e) c` preserves `W`.
  have hW (y : C) : ∀ v ∈ W, x * (e * y * e) * c * v ∈ W := fun v hv ↦
    ⟨by rw [mul_assoc _ v, hv.1], fun z hz z' hz' ↦ by
      rw [mul_assoc, mul_assoc, hρ, hx z hz z' hz', zero_mul]⟩
  obtain ⟨d, hd⟩ := exists_differential_eq_mulLeft k (x * (e * a * e) * c)
  obtain ⟨d', hd'⟩ := exists_differential_eq_mulLeft k (x * (e * b * e) * c)
  have h := hI.isParabolic.differential_comm_of_mapsTo (H := H) hWL
    (fun y hy z hz v hv ↦ by rw [hswap, hv.2 y hy z hz, add_zero])
    (fun v hv ↦ by rw [hd]; exact hW a v hv) (fun v hv ↦ by rw [hd']; exact hW b v hv) hxW
  rw [hd, hd', hd, hd'] at h
  -- Multiply the equation by `e c` on the left.
  have he2 : e * c * x = e := by rw [mul_assoc, hc, he.eq]
  have key (y z : C) : e * c * (x * (e * y * e) * c * (x * (e * z * e) * c * x)) =
      e * y * e * (e * z * e) := by
    calc _ = (e * c * x) * (e * y) * (e * c * x) * ((e * z) * (e * c * x)) := by
          simp only [mul_assoc]
      _ = _ := by rw [he2, ← mul_assoc e e y, he.eq]
  exact (key a b).symm.trans ((congrArg (e * c * ·) h).trans (key b a))

/-- **Endomorphisms of the simple summands commute.** Let `C` be a finite-dimensional algebra over a
field `k` of characteristic zero that is isomorphic, as a ring, to the endomorphism ring of a direct
sum of simple objects `D j` of a preadditive category with kernels. Here a direct sum is a bicone
whose projections make it the product of the `D j`. If the unit group of `C` has a Borel subgroup
over `k`, then the endomorphism ring of every `D i` is commutative. -/
theorem comp_comm_of_isBorel (hI : HopfIdeal.IsBorel k (coordinateHopfAlgebra k C) I)
    {𝒜 : Type v} [Category.{w} 𝒜] [Preadditive 𝒜] [HasKernels 𝒜] {J : Type*} {D : J → 𝒜}
    [∀ j, Simple (D j)] {B : Bicone D} (hB : IsLimit B.toCone) (f : C ≃+* End B.pt) (i : J)
    (x y : D i ⟶ D i) : x ≫ y = y ≫ x := by
  classical
  -- `p` is the projection onto the summand `D i`. A nonzero `z` that factors through `p` is nonzero
  -- into some summand `D j`, and there it is an isomorphism from `D i` by Schur's lemma.
  let p : End B.pt := .of (B.π i ≫ B.ι i)
  have hp : IsIdempotentElem p := by
    ext
    simp [p]
  have hp' (z : End B.pt) (hz : z * p = z) (hz0 : z ≠ 0) : ∃ c, c * z = p := by
    obtain ⟨j, hj⟩ : ∃ j, z.asHom ≫ B.π j ≠ 0 := by
      by_contra! h
      exact hz0 (End.ext (hB.hom_ext fun j ↦ by simpa using h j.as))
    have hz' : z.asHom ≫ B.π j = B.π i ≫ B.ι i ≫ z.asHom ≫ B.π j := by
      conv_lhs => rw [← hz, End.mul_asHom]
      simp [p]
    have : IsIso (B.ι i ≫ z.asHom ≫ B.π j) :=
      isIso_of_hom_simple fun h ↦ hj (by rw [hz', h, comp_zero])
    refine ⟨.of (B.π j ≫ inv (B.ι i ≫ z.asHom ≫ B.π j) ≫ B.ι i), End.ext ?_⟩
    simp only [End.mul_asHom]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz').trans ?_)
    simp [p]
  have h := (commute_mul_mul_of_isBorel hI (e := f.symm p) (hp.map f.symm)
    (fun z hz hz0 ↦ by
      obtain ⟨c, hc⟩ := hp' (f z) (by simpa using congrArg f hz) (by simpa using hz0)
      exact ⟨f.symm c, f.injective (by simpa using hc)⟩)
    (f.symm (.of (B.π i ≫ y ≫ B.ι i))) (f.symm (.of (B.π i ≫ x ≫ B.ι i)))).map f
  have h' := congrArg (B.ι i ≫ End.asHom · ≫ B.π i) h.eq
  simpa [p] using h'

end TauCeti.UnitGroup
