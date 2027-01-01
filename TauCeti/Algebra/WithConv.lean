/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.WithConv

/-!
# Scalar towers on the convolution type synonym, its torsion and its finiteness

The scalar actions on `WithConv` are transported pointwise. They preserve scalar towers and
torsion-freeness, independently of any convolution multiplication. The synonym of a finite type is
finite; for example the group of points of an affine group of finite type with values in a finite
algebra is finite.
-/

public section

namespace WithConv

/-- A scalar tower passes through the convolution type synonym. -/
instance isScalarTower {R S M : Type*} [Monoid R] [Monoid S] [SMul R S]
    [MulAction R M] [MulAction S M] [IsScalarTower R S M] :
    IsScalarTower R S (WithConv M) where
  smul_assoc r s m := WithConv.ofConv_injective (smul_assoc r s m.ofConv)

/-- The convolution type synonym of a torsion-free module is torsion-free. -/
instance isTorsionFree {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (WithConv M) :=
  WithConv.ofConv_injective.moduleIsTorsionFree _ WithConv.ofConv_smul

/-- The convolution type synonym of a finite type is finite. -/
instance finite {A : Type*} [Finite A] : Finite (WithConv A) :=
  Finite.of_equiv A (WithConv.equiv A).symm

end WithConv
