/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric

/-!
# Corestriction along a map of commutative bialgebras is braided

The finitely generated comodules over a commutative bialgebra form a symmetric monoidal category,
with the swap of tensor factors as the braiding. Corestriction along a bialgebra map does not change
the underlying modules, so it preserves this braiding.

For coordinate algebras of affine group schemes this says that restriction of representations along
a homomorphism of groups is a symmetric monoidal functor.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w}
  [CommSemiring C] [Bialgebra R C] [CommSemiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- Corestriction along a map of commutative bialgebras is a braided monoidal functor. -/
noncomputable instance instBraidedCorestrict :
    (corestrict.{u, v, w, u} (R := R) f.toCoalgHom).Braided where
  toMonoidal := instMonoidalCorestrict f
  braided M N := hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp]
    -- The tensor comparisons are identities on the underlying modules, and both braidings are the
    -- swap.
    exact TensorProduct.ext' fun x y ↦ (braiding_hom_apply (M := M) (N := N) x y).trans
      (braiding_hom_apply (M := (corestrict f.toCoalgHom).obj M)
        (N := (corestrict f.toCoalgHom).obj N) x y).symm

end TauCeti.FGComoduleCat
