/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Closed subgroup schemes, their ideal sheaves and their points

A closed subgroup scheme `P` of a group scheme `G` is determined by the ideal sheaf of its
inclusion (`TauCeti.ClosedSubgroupScheme.eq_iff_ker_eq`). This file reads the two basic relations
off that ideal sheaf: a point of `G` with values in a scheme `T` factors through `P` exactly when
it kills the ideal sheaf (`TauCeti.ClosedSubgroupScheme.exists_comp_arrow_iff`), and `P ≤ Q` exactly
when the ideal sheaf of `Q` is contained in that of `P`
(`TauCeti.ClosedSubgroupScheme.le_iff_ker_le`).

## Main results

* `TauCeti.ClosedSubgroupScheme.ker_mk_arrow`: the ideal sheaf of the closed subgroup scheme
  represented by a closed immersion `i` is the kernel of `i`.
* `TauCeti.ClosedSubgroupScheme.exists_comp_arrow_iff`: the points of a closed subgroup scheme.
* `TauCeti.ClosedSubgroupScheme.le_iff_ker_le`: the order on closed subgroup schemes.
* `TauCeti.ClosedSubgroupScheme.eq_iff_ker_eq`: a closed subgroup scheme is determined by its ideal
  sheaf.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace TauCeti.ClosedSubgroupScheme

universe u

variable {X : Scheme.{u}} {G : Grp (Over X)}

/-- The ideal sheaf of the closed subgroup scheme represented by a closed immersion `i` is the
ideal sheaf of `i`. -/
@[simp]
theorem ker_mk_arrow {K : Grp (Over X)} (i : K ⟶ G) [IsClosedImmersion i.hom.hom.left] :
    (mk i).val.arrow.hom.hom.left.ker = i.hom.hom.left.ker := by
  let e := ((Grp.forget _) ⋙ Over.forget _).mapIso (mkIso i)
  have h : e.inv ≫ (mk i).val.arrow.hom.hom.left = i.hom.hom.left :=
    congrArg (fun f ↦ f.hom.hom.left) (mkIso_inv_comp_arrow i)
  exact (Scheme.Hom.ker_comp_of_isIso e.inv _).symm.trans (congrArg Scheme.Hom.ker h)

/-- **The points of a closed subgroup scheme.** A `T`-point `a` of `G` factors through the closed
subgroup scheme `P` if and only if it kills the ideal sheaf of `P`. -/
theorem exists_comp_arrow_iff (P : ClosedSubgroupScheme G) {T : Over X} {a : T ⟶ G.X} :
    (∃ b, b ≫ P.val.arrow.hom.hom = a) ↔ P.val.arrow.hom.hom.left.ker ≤ a.left.ker := by
  refine ⟨?_, fun h ↦ ⟨closedImmersionOverLift _ a h, closedImmersionOverLift_comp _ a h⟩⟩
  rintro ⟨b, rfl⟩
  exact b.left.le_ker_comp _

/-- A closed subgroup scheme `P` is contained in `Q` if and only if the ideal sheaf of `Q` is
contained in that of `P`. -/
theorem le_iff_ker_le {P Q : ClosedSubgroupScheme G} :
    P ≤ Q ↔ Q.val.arrow.hom.hom.left.ker ≤ P.val.arrow.hom.hom.left.ker := by
  rw [← exists_comp_arrow_iff]
  refine ⟨fun h ↦ ⟨(Subobject.ofLE P.val Q.val h).hom.hom, ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · exact congrArg (fun g ↦ g.hom.hom) (Subobject.ofLE_arrow (X := P.val) (Y := Q.val) h)
  · have : Mono Q.val.arrow.hom.hom := Over.mono_of_mono_left _
    have : IsMonHom (f ≫ Q.val.arrow.hom.hom) := by rw [hf]; infer_instance
    have := isMonHom_of_comp_mono f Q.val.arrow.hom.hom
    exact Subobject.le_of_comm (X := P.val) (Y := Q.val) (Grp.homMk f) (by ext1; exact hf)

/-- **A closed subgroup scheme is determined by its ideal sheaf**: two closed subgroup schemes are
equal if and only if their inclusions have the same ideal sheaf. -/
theorem eq_iff_ker_eq {P Q : ClosedSubgroupScheme G} :
    P = Q ↔ P.val.arrow.hom.hom.left.ker = Q.val.arrow.hom.hom.left.ker := by
  rw [le_antisymm_iff, le_iff_ker_le, le_iff_ker_le, le_antisymm_iff, and_comm]

end TauCeti.ClosedSubgroupScheme
