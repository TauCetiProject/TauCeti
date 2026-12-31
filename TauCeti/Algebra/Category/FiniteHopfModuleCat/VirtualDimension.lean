/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Biproducts
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.EssentiallySmall
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic

/-!
# Virtual dimension of finite-dimensional bialgebra modules

Underlying vector-space dimension is additive on biproducts, multiplicative on the coproduct
tensor product, and one on the tensor unit. It therefore defines an integer-valued character of
the split Grothendieck ring of finite-dimensional modules over any bialgebra.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteHopfModuleCat

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H]

/-- Underlying vector-space dimension as a biproduct-additive invariant. -/
private def finrankInvariant :
    SplitK0.AdditiveInvariant (FiniteHopfModuleCat k H) ℤ where
  obj M := Module.finrank k M
  map_iso _ _ e := by
    exact_mod_cast (isoToLinearEquiv e).restrictScalars k |>.finrank_eq
  map_biprod M N := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast
      ((isoToLinearEquiv (biprodIsoProd M N)).restrictScalars k |>.finrank_eq.trans
        Module.finrank_prod)

/-- The virtual dimension of finite-dimensional modules over a bialgebra. -/
def virtualDimension : SplitK0.{max u v} (FiniteHopfModuleCat k H) →+* ℤ :=
  SplitK0.liftRingHom (finrankInvariant k H)
    (by
      simp only [finrankInvariant]
      exact_mod_cast (BialgebraModule.trivialEquiv k H).finrank_eq.trans
        (Module.finrank_self k))
    fun M N => by
      simp only [finrankInvariant]
      exact_mod_cast (BialgebraModule.tensorEquiv k H M N).finrank_eq.trans
        Module.finrank_tensorProduct

/-- Virtual dimension evaluates on an actual module as its underlying vector-space dimension. -/
@[simp]
theorem virtualDimension_of (M : FiniteHopfModuleCat k H) :
    virtualDimension k H (SplitK0.of M : SplitK0.{max u v} (FiniteHopfModuleCat k H)) =
      Module.finrank k M :=
  SplitK0.liftRingHom_of _ _ _ M

end TauCeti.FiniteHopfModuleCat
