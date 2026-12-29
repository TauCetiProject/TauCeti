/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import TauCeti.AlgebraicGeometry.AbelianScheme.Retract
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Idempotent

/-!
# The abelian scheme cut out by an idempotent endomorphism

Let `A` be a commutative abelian scheme over an arbitrary scheme `S`, and let `e` be an idempotent
of the ring `End A`. The scheme-theoretic kernel of `1 - e` is the closed subgroup scheme of points
fixed by `e`. It is a retract of `A`, through `e` (`TauCeti.GroupScheme.kernelOneSubRetract`), and
therefore an abelian scheme.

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

/-- **The abelian scheme cut out by an idempotent.** For an idempotent endomorphism `e` of a
commutative abelian scheme `A`, the scheme-theoretic kernel of `1 - e` is an abelian scheme, because
it is a retract of `A`. -/
-- Exposed so that `(ofIdempotent A e he).toOver` is definitionally the kernel, with its group law.
@[expose] noncomputable def ofIdempotent : AbelianScheme S :=
  ofRetract A (G := (kernel (oneSub e)).X) ((kernelOneSubRetract he).map (Grp.forget (Over S)))

/-- The abelian scheme cut out by `e` is the scheme-theoretic kernel of `1 - e`. -/
@[simp]
theorem ofIdempotent_toOver : (ofIdempotent A e he).toOver = (kernel (oneSub e)).X :=
  (rfl)

instance isCommMonObj_ofIdempotent : IsCommMonObj (ofIdempotent A e he).toOver :=
  inferInstanceAs (IsCommMonObj (kernel (oneSub e)).X)

/-- The inclusion in `A` of the abelian scheme cut out by an idempotent `e`. -/
noncomputable def ofIdempotentι :
    CommGrp.mk (ofIdempotent A e he).toOver ⟶ CommGrp.mk A.toOver :=
  InducedCategory.homMk (kernel.ι (oneSub e))

/-- The retraction of `A` onto the abelian scheme cut out by an idempotent `e`. -/
noncomputable def ofIdempotentπ :
    CommGrp.mk A.toOver ⟶ CommGrp.mk (ofIdempotent A e he).toOver :=
  InducedCategory.homMk (kernelOneSubRetract he).r

/-- The inclusion of the abelian scheme cut out by `e` is the inclusion of the kernel of
`1 - e`. -/
theorem ofIdempotentι_hom_hom_hom :
    (ofIdempotentι A e he).hom.hom.hom = (kernel.ι (oneSub e)).hom.hom :=
  (rfl)

@[reassoc (attr := simp)]
theorem ofIdempotentι_comp_π :
    ofIdempotentι A e he ≫ ofIdempotentπ A e he = 𝟙 _ :=
  -- By definition, `ofIdempotentι` and `ofIdempotentπ` are given by the inclusion of the kernel and
  -- by the retraction, so the underlying morphism of their composite is the composite of these.
  InducedCategory.hom_ext <| (congrArg (· ≫ (kernelOneSubRetract he).r)
    (kernelOneSubRetract_i he)).symm.trans (kernelOneSubRetract he).retract

@[reassoc (attr := simp)]
theorem ofIdempotentπ_comp_ι :
    ofIdempotentπ A e he ≫ ofIdempotentι A e he = e.asHom :=
  -- As above, the underlying morphism of the composite is that of the kernel and its retraction.
  InducedCategory.hom_ext (kernelOneSubRetract_r_comp_ι he)

/-- **The abelian scheme cut out by an idempotent is a closed subgroup scheme.** -/
instance isClosedImmersion_ofIdempotentι :
    IsClosedImmersion (ofIdempotentι A e he).hom.hom.hom.left := by
  have : IsSeparated (Grp.mk A.toOver).X.hom := inferInstanceAs (IsSeparated A.toOver.hom)
  rw [ofIdempotentι_hom_hom_hom]
  exact inferInstanceAs (IsClosedImmersion (kernel.ι (oneSub e)).hom.hom.left)

/-- A point of `A` lies in the abelian scheme cut out by an idempotent `e` exactly when it is fixed
by `e`. -/
theorem exists_comp_ofIdempotentι_iff {T : Over S} (x : T ⟶ A.toOver) :
    (∃ y : T ⟶ (ofIdempotent A e he).toOver, y ≫ (ofIdempotentι A e he).hom.hom.hom = x) ↔
      x ≫ e.asHom.hom.hom.hom = x := by
  rw [ofIdempotentι_hom_hom_hom]
  exact (exists_comp_kernel_ι_hom_iff (f := oneSub e) x).trans
    (comp_oneSub_hom_hom_eq_one_iff (e := e) x)

end TauCeti.AlgebraicGeometry.AbelianScheme
