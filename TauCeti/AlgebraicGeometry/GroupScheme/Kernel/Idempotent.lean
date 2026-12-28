/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# The kernel of `1 - e` for an idempotent endomorphism `e` of a commutative group scheme

Let `G` be a commutative group scheme over an arbitrary scheme `S`, and let `e` be an endomorphism
of `G`. The scheme-theoretic kernel of `1 - e` is the subgroup scheme of points fixed by `e`. If `e`
is idempotent, then this kernel is a retract of `G`, through `e`.

## Main definitions

* `TauCeti.GroupScheme.oneSub`: the homomorphism `1 - e`, which is `x ↦ x / e x` on points
  (`TauCeti.GroupScheme.comp_oneSub_hom_hom`).
* `TauCeti.GroupScheme.kernelOneSubRetract`: for an idempotent `e`, the kernel of `1 - e` as a
  retract of `G`, with retraction `e`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : CommGrp (Over S)} (e : End G)

/-- The homomorphism `1 - e` of group schemes, for an endomorphism `e` of a commutative group scheme
`G`. Its kernel is the subgroup scheme of points fixed by `e`. -/
noncomputable def oneSub : G.toGrp ⟶ G.toGrp :=
  (𝟙 G - e.asHom).hom

/-- The underlying morphism of `1 - e` is the quotient of the identity by that of `e`, for the group
law on points. -/
theorem oneSub_hom_hom : (oneSub e).hom.hom = 𝟙 G.X / e.asHom.hom.hom.hom :=
  CommGrp.sub_hom_hom_hom (𝟙 G) e.asHom

variable {e}

/-- The homomorphism `1 - e` sends a point `x` to `x / e x`. -/
theorem comp_oneSub_hom_hom {T : Over S} (x : T ⟶ G.X) :
    x ≫ (oneSub e).hom.hom = x / (x ≫ e.asHom.hom.hom.hom) := by
  rw [oneSub_hom_hom, GrpObj.comp_div, Category.comp_id]

/-- The points killed by `1 - e` are the points fixed by `e`. -/
@[simp]
theorem comp_oneSub_hom_hom_eq_one_iff {T : Over S} (x : T ⟶ G.X) :
    x ≫ (oneSub e).hom.hom = 1 ↔ x ≫ e.asHom.hom.hom.hom = x := by
  rw [comp_oneSub_hom_hom, div_eq_one, eq_comm]

variable (e) in
/-- A point of the kernel of `1 - e` is fixed by `e`. -/
@[reassoc]
theorem kernel_ι_oneSub_comp_asHom_hom : kernel.ι (oneSub e) ≫ e.asHom.hom = kernel.ι (oneSub e) :=
  Grp.hom_ext _ _ ((comp_oneSub_hom_hom_eq_one_iff _).1 (kernel_ι_comp_hom _))

/-- An idempotent `e`, as a homomorphism of group schemes, is killed by `1 - e`. -/
private theorem hom_comp_oneSub (he : IsIdempotentElem e) : e.asHom.hom ≫ oneSub e = 0 := by
  have h : e.asHom.hom.hom.hom ≫ e.asHom.hom.hom.hom = e.asHom.hom.hom.hom := by
    rw [← Grp.comp_hom_hom, ← CommGrp.comp_hom, ← End.mul_asHom, he.eq]
  refine Grp.hom_ext _ _ (((comp_oneSub_hom_hom_eq_one_iff _).2 h).trans ?_)
  rw [Grp.zero_hom, Mon.zero_hom, Hom.one_def]

/-- For an idempotent endomorphism `e` of a commutative group scheme `G`, the kernel of `1 - e` is a
retract of `G` in the category of group schemes: the inclusion is that of the kernel
(`kernelOneSubRetract_i`) and the retraction is `e` (`kernelOneSubRetract_r_comp_ι`). -/
noncomputable def kernelOneSubRetract (he : IsIdempotentElem e) :
    Retract (kernel (oneSub e)) G.toGrp where
  i := kernel.ι (oneSub e)
  r := kernel.lift _ e.asHom.hom (hom_comp_oneSub he)
  retract := equalizer.hom_ext <| by
    rw [Category.assoc, kernel.lift_ι, kernel_ι_oneSub_comp_asHom_hom, Category.id_comp]

variable (he : IsIdempotentElem e)

@[simp]
theorem kernelOneSubRetract_i : (kernelOneSubRetract he).i = kernel.ι (oneSub e) :=
  (rfl)

@[reassoc (attr := simp)]
theorem kernelOneSubRetract_r_comp_ι :
    (kernelOneSubRetract he).r ≫ kernel.ι (oneSub e) = e.asHom.hom :=
  kernel.lift_ι _ _ _

end TauCeti.GroupScheme
