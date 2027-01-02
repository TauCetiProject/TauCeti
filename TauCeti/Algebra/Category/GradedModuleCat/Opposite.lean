/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.GradedModule.Opposite

/-!
# Graded modules over the ordinary double opposite

Restriction along `AlgEquiv.opOp` identifies the graded module category of the
double opposite with the original category. The equivalence preserves the scalar
action on morphisms and commutes with every internal shift.

Adapted from the unpublished `KoszulLeftDoubleHead.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory GradedModuleCat

universe z u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ)

local notation "GG" => G.opposite.opposite
local notation "e₂" => AlgEquiv.opOp k A

/-- Scalar restriction from the double opposite with its homogeneous algebra equivalence.
The forward functor is explicitly restriction so that its action on maps computes. -/
abbrev leftDoubleEquivalence :
    GradedModuleCat.{z} (GG).piece ≌ GradedModuleCat.{z} G.piece :=
  (restrictScalarsEquivalenceOfAlgEquiv.{z} e₂
    (opOp_mem_opposite_opposite_piece_iff G)).changeFunctor
    (eqToIso (restrictScalarsEquivalenceOfAlgEquiv_functor e₂
      (opOp_mem_opposite_opposite_piece_iff G)))

instance : (leftDoubleEquivalence.{z} G).functor.Additive :=
  inferInstanceAs (GradedModuleCat.restrictScalars.{z} (AlgEquiv.toAlgHom e₂)
    (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G))).Additive

instance : (leftDoubleEquivalence.{z} G).functor.Linear k :=
  inferInstanceAs ((GradedModuleCat.restrictScalars.{z} (AlgEquiv.toAlgHom e₂)
    (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G))).Linear k)

/-- The natural shift comparison for the double-opposite functor. -/
abbrev leftDoubleShiftIso (p : ℤ) :
    shiftFunctor p ⋙ (leftDoubleEquivalence.{z} G).functor ≅
      (leftDoubleEquivalence.{z} G).functor ⋙ shiftFunctor p :=
  restrictScalarsShiftIso (AlgEquiv.toAlgHom e₂)
    (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G)) p

/-- Double-opposite restriction commutes with the internal shift at every object. -/
abbrev leftDoubleShift (p : ℤ) (M : GradedModuleCat.{z} (GG).piece) :
    (leftDoubleEquivalence.{z} G).functor.obj (M.shiftObj p) ≅
      ((leftDoubleEquivalence.{z} G).functor.obj M).shiftObj p :=
  (leftDoubleShiftIso G p).app M

/-- The shift comparison acts on the underlying module by the identity. -/
@[simp↓] theorem leftDoubleShift_apply (p : ℤ) (M : GradedModuleCat.{z} (GG).piece) (x : M) :
    (leftDoubleShift G p M).hom.hom x = x :=
  LinearMap.congr_fun
    (restrictScalarsShiftIso_hom_app_hom (AlgEquiv.toAlgHom e₂)
      (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G)) p M) x

/-- The inverse shift comparison also preserves the underlying vector. -/
@[simp↓] theorem leftDoubleShift_inv_apply (p : ℤ) (M : GradedModuleCat.{z} (GG).piece) (x : M) :
    (leftDoubleShift G p M).inv.hom x = x :=
  LinearMap.congr_fun
    (restrictScalarsShiftIso_inv_app_hom (AlgEquiv.toAlgHom e₂)
      (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G)) p M) x

end TauCeti.InternalGrading
