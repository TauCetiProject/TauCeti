/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import TauCeti.RingTheory.WittVector.Truncated.FiniteType

import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Finite type on affine opens for the Witt structure sheaf

Suppose `X` is locally of finite type over a perfect ring of characteristic `p`.
Then the map of Witt sheaves induced by a morphism `f : X ⟶ Y` can be used in the
affine criteria for local finite type and finiteness. For a finite morphism the
criterion retains the requirement that inverse images of affine opens be affine.

Over a perfect field, sections of `WₙO_X` on affine opens are Noetherian rings.
This permits the use of Noetherian module theory for Witt ideals on these charts.

## References

* A. Chatzistamatiou and K. Rülling, *Hodge-Witt cohomology and Witt-rational
  singularities*, §1.1.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : ℕ) [Fact p.Prime]

section PerfectRing

variable {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p]

/-- For positive length, testing local finite type on affine opens gives the
same answer with the Witt sheaf as with the structure sheaf. -/
theorem locallyOfFiniteType_iff_truncatedWittVectorSheafMap (f : X ⟶ Y)
    (π : X ⟶ Spec (.of R)) [LocallyOfFiniteType π] (n : ℕ) [NeZero n] :
    LocallyOfFiniteType f ↔
      ∀ {U : Y.Opens} (_ : IsAffineOpen U) {V : X.Opens} (_ : IsAffineOpen V)
        (e : V ≤ f ⁻¹ᵁ U),
        ((f.truncatedWittVectorSheafMap p n).hom.app (op U) ≫
          (X.truncatedWittVectorSheaf p n).obj.map (homOfLE e).op).hom.FiniteType := by
  rw [locallyOfFiniteType_iff]
  refine forall_congr' fun U => forall_congr' fun _ => forall_congr' fun V =>
    forall_congr' fun hV => forall_congr' fun e => ?_
  -- Identify the pushforward sections with the Witt ring over the preimage.
  -- The objects in the composite are only definitionally the functor values.
  have he : (f.truncatedWittVectorSheafMap p n).hom.app (op U) ≫
      (X.truncatedWittVectorSheaf p n).obj.map (homOfLE e).op =
      (CommRingCat.truncatedWittVector p n).map (f.appLE U V e) := by
    rw [truncatedWittVectorSheafMap_hom_app, Scheme.truncatedWittVectorSheaf_obj_map]
    exact ((CommRingCat.truncatedWittVector p n).map_comp (f.app U)
      (X.presheaf.map (homOfLE e).op)).symm
  rw [he]
  let φ := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appLE ⊤ V le_top).hom
  have hp : (p : Γ(X, V)) = 0 := by rw [← map_natCast φ, CharP.cast_eq_zero R p, map_zero]
  exact (TruncatedWittVector.finiteType_map_iff (n := n) (f.appLE U V e).hom hp
    (TauCeti.powRingHom_finite hp φ (π.finiteType_ΓSpecIso_inv_comp_appLE hV))).symm

/-- For positive length, a morphism is finite if and only if it is affine and the
maps on Witt sections over affine opens of the target are finite. -/
theorem isFinite_iff_truncatedWittVectorSheafMap (f : X ⟶ Y)
    (π : X ⟶ Spec (.of R)) [LocallyOfFiniteType π] (n : ℕ) [NeZero n] :
    IsFinite f ↔ IsAffineHom f ∧ ∀ U : Y.Opens, IsAffineOpen U →
      ((f.truncatedWittVectorSheafMap p n).hom.app (op U)).hom.Finite := by
  rw [isFinite_iff]
  refine and_congr_right fun hf => forall_congr' fun U => forall_congr' fun hU => ?_
  rw [truncatedWittVectorSheafMap_hom_app]
  let φ := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appLE ⊤ (f ⁻¹ᵁ U) le_top).hom
  have hp : (p : Γ(X, f ⁻¹ᵁ U)) = 0 := by rw [← map_natCast φ, CharP.cast_eq_zero R p, map_zero]
  exact (TruncatedWittVector.finite_map_iff (n := n) (f.app U).hom hp
    (TauCeti.powRingHom_finite hp φ (π.finiteType_ΓSpecIso_inv_comp_appLE (hU.preimage f)))).symm

end PerfectRing

/-- Over a perfect field, the rings of truncated Witt sections on affine opens
of a scheme locally of finite type are Noetherian. -/
theorem isNoetherianRing_truncatedWittVectorSheaf_obj {k : Type u} [Field k]
    [CharP k p] [PerfectRing k p] (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (n : ℕ) {U : X.Opens} (hU : IsAffineOpen U) :
    IsNoetherianRing ((X.truncatedWittVectorSheaf p n).obj.obj (op U)) := by
  let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U le_top).hom
  -- Restrict scalars along the surjection from the full Witt DVR to its truncation.
  let ψ := (TruncatedWittVector.map (p := p) n φ).comp (WittVector.truncate n)
  let _ := ψ.toAlgebra
  have : Algebra.FiniteType (WittVector p k) (TruncatedWittVector p n Γ(X, U)) :=
    (TruncatedWittVector.finiteType_map n φ (π.finiteType_ΓSpecIso_inv_comp_appLE hU)).comp
      (.of_surjective _ (WittVector.truncate_surjective p n k))
  rw [Scheme.truncatedWittVectorSheaf_obj_obj, CommRingCat.truncatedWittVector_obj]
  exact Algebra.FiniteType.isNoetherianRing (WittVector p k) (TruncatedWittVector p n Γ(X, U))

end AlgebraicGeometry.Scheme.Hom
