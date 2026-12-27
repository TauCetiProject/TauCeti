/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import TauCeti.AlgebraicGeometry.AbelianScheme.Retract
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# The abelian scheme cut out by an idempotent endomorphism

Let `A` be a commutative abelian scheme over an arbitrary scheme `S`, and let `e` be an idempotent
of the ring `End A`. The scheme-theoretic kernel of `1 - e` is the closed subgroup scheme of points
fixed by `e`. It is a retract of `A`, through `e`, and therefore an abelian scheme.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.ofIdempotent`: the kernel of `1 - e` as an abelian
  scheme.
* `TauCeti.AlgebraicGeometry.AbelianScheme.ofIdempotentι` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.ofIdempotentπ`: its inclusion in `A`, a closed immersion,
  and the retraction induced by `e`.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2 and its proof.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj TauCeti.GroupScheme

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
  (e : End (CommGrp.mk A.toOver)) (he : IsIdempotentElem e)

/-- The homomorphism `1 - e` of group schemes, for an endomorphism `e` of a commutative abelian
scheme `A`. Its kernel is the subgroup scheme of points fixed by `e`. -/
noncomputable def oneSub : Grp.mk A.toOver ⟶ Grp.mk A.toOver :=
  (CommGrp.forget₂Grp (Over S)).map (𝟙 (CommGrp.mk A.toOver) - e.asHom)

variable {A e} in
/-- The points killed by `1 - e` are the points fixed by `e`. -/
@[simp]
theorem comp_oneSub_hom_hom_eq_one_iff {T : Over S} (x : T ⟶ A.toOver) :
    x ≫ (oneSub A e).hom.hom = 1 ↔ x ≫ e.asHom.hom.hom.hom = x := by
  have h : x ≫ (oneSub A e).hom.hom = x / (x ≫ e.asHom.hom.hom.hom) := by
    refine (congrArg (x ≫ ·) (CommGrp.sub_hom_hom_hom (𝟙 (CommGrp.mk A.toOver)) e.asHom)).trans ?_
    rw [GrpObj.comp_div]
    exact congrArg (· / _) (Category.comp_id x)
  rw [h, div_eq_one, eq_comm]

variable {A e}

include he in
/-- An idempotent `e` takes values in the points fixed by `e`. -/
private theorem comp_self_hom :
    e.asHom.hom.hom.hom ≫ e.asHom.hom.hom.hom = e.asHom.hom.hom.hom :=
  congrArg (fun g ↦ g.asHom.hom.hom.hom) he.eq

include he in
/-- An idempotent `e`, as a homomorphism of group schemes, is killed by `1 - e`. -/
private theorem map_comp_oneSub :
    (CommGrp.forget₂Grp (Over S)).map e.asHom ≫ oneSub A e = 0 := by
  refine Grp.hom_ext _ _ (((comp_oneSub_hom_hom_eq_one_iff _).2 (comp_self_hom he)).trans ?_)
  rw [Grp.zero_hom, Mon.zero_hom, Hom.one_def]
  -- The two sides differ only in how the underlying object of `A` is written.
  rfl

variable (e) in
/-- A point of the kernel of `1 - e` is fixed by `e`. -/
private theorem ι_comp :
    (kernel.ι (oneSub A e)).hom.hom ≫ e.asHom.hom.hom.hom = (kernel.ι (oneSub A e)).hom.hom :=
  (comp_oneSub_hom_hom_eq_one_iff _).1 (kernel_ι_comp_hom _)

/-- The retraction of `A` onto the kernel of `1 - e` induced by an idempotent `e`. -/
private noncomputable def kernelRetraction : Grp.mk A.toOver ⟶ kernel (oneSub A e) :=
  kernel.lift _ ((CommGrp.forget₂Grp (Over S)).map e.asHom) (map_comp_oneSub he)

private theorem kernelRetraction_comp_ι :
    (kernelRetraction he).hom.hom ≫ (kernel.ι (oneSub A e)).hom.hom = e.asHom.hom.hom.hom :=
  congrArg (fun g ↦ g.hom.hom) (kernel.lift_ι _ _ (map_comp_oneSub he))

private theorem ι_comp_kernelRetraction :
    (kernel.ι (oneSub A e)).hom.hom ≫ (kernelRetraction he).hom.hom = 𝟙 _ :=
  kernel_hom_ext (by rw [Category.assoc, kernelRetraction_comp_ι, ι_comp, Category.id_comp])

variable (A e)

/-- For an idempotent endomorphism `e` of a commutative abelian scheme `A`, the kernel of `1 - e` is
a retract of `A`: the retraction is `e`. -/
noncomputable def kernelOneSubRetract : Retract (kernel (oneSub A e)).X A.toOver where
  i := (kernel.ι (oneSub A e)).hom.hom
  r := (kernelRetraction he).hom.hom
  retract := ι_comp_kernelRetraction he

/-- **The abelian scheme cut out by an idempotent.** For an idempotent endomorphism `e` of a
commutative abelian scheme `A`, the scheme-theoretic kernel of `1 - e` is an abelian scheme, because
it is a retract of `A`. -/
-- Exposed so that `(ofIdempotent A e he).toOver` is definitionally the kernel, with its group law.
@[expose] noncomputable def ofIdempotent : AbelianScheme S :=
  ofRetract A (kernelOneSubRetract A e he)

/-- The abelian scheme cut out by `e` is the scheme-theoretic kernel of `1 - e`. -/
@[simp]
theorem ofIdempotent_toOver : (ofIdempotent A e he).toOver = (kernel (oneSub A e)).X :=
  (rfl)

instance isCommMonObj_ofIdempotent : IsCommMonObj (ofIdempotent A e he).toOver :=
  inferInstanceAs (IsCommMonObj (kernel (oneSub A e)).X)

/-- The inclusion in `A` of the abelian scheme cut out by an idempotent `e`. -/
noncomputable def ofIdempotentι :
    CommGrp.mk (ofIdempotent A e he).toOver ⟶ CommGrp.mk A.toOver :=
  InducedCategory.homMk (kernel.ι (oneSub A e))

/-- The retraction of `A` onto the abelian scheme cut out by an idempotent `e`. -/
noncomputable def ofIdempotentπ :
    CommGrp.mk A.toOver ⟶ CommGrp.mk (ofIdempotent A e he).toOver :=
  InducedCategory.homMk (kernelRetraction he)

/-- The inclusion of the abelian scheme cut out by `e` is the inclusion of the kernel of
`1 - e`. -/
theorem ofIdempotentι_hom_hom_hom :
    (ofIdempotentι A e he).hom.hom.hom = (kernel.ι (oneSub A e)).hom.hom :=
  (rfl)

@[reassoc (attr := simp)]
theorem ofIdempotentι_comp_π :
    ofIdempotentι A e he ≫ ofIdempotentπ A e he = 𝟙 _ :=
  CommGrp.hom_ext _ _ (ι_comp_kernelRetraction he)

@[reassoc (attr := simp)]
theorem ofIdempotentπ_comp_ι :
    ofIdempotentπ A e he ≫ ofIdempotentι A e he = e.asHom :=
  CommGrp.hom_ext _ _ (kernelRetraction_comp_ι he)

/-- **The abelian scheme cut out by an idempotent is a closed subgroup scheme.** -/
instance isClosedImmersion_ofIdempotentι :
    IsClosedImmersion (ofIdempotentι A e he).hom.hom.hom.left :=
  have : IsSeparated (Grp.mk A.toOver).X.hom := inferInstanceAs (IsSeparated A.toOver.hom)
  inferInstanceAs (IsClosedImmersion (kernel.ι (oneSub A e)).hom.hom.left)

/-- A point of `A` lies in the abelian scheme cut out by an idempotent `e` exactly when it is fixed
by `e`. -/
theorem exists_comp_ofIdempotentι_iff {T : Over S} (x : T ⟶ A.toOver) :
    (∃ y : T ⟶ (ofIdempotent A e he).toOver, y ≫ (ofIdempotentι A e he).hom.hom.hom = x) ↔
      x ≫ e.asHom.hom.hom.hom = x :=
  (exists_comp_kernel_ι_hom_iff (f := oneSub A e) x).trans (comp_oneSub_hom_hom_eq_one_iff x)

end TauCeti.AlgebraicGeometry.AbelianScheme
