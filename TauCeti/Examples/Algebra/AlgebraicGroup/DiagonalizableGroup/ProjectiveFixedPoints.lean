/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Torus
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension

/-!
# Sharpness of the torus fixed-point bound

The diagonal torus of `GL_(n+1)` on the projective space of the standard representation has
exactly `n + 1` closed fixed points, the coordinate lines. This equals the dimension of the
projective space plus one.
-/

public section

open AlgebraicGeometry WithConv TopologicalSpace
open TauCeti.Comodule

namespace TauCeti.Examples.TorusFixedPoints

universe u

section Standard

variable (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)

attribute [local instance] GeneralLinear.standardComodule

private abbrev TorusChars (n : ℕ) : Type u := Multiplicative (ULift.{u} (Fin n) →₀ ℤ)

private abbrev TorusCoord (k : Type u) [Semiring k] (n : ℕ) : Type u :=
  MonoidAlgebra k (TorusChars.{u} n)

private abbrev ProjectiveStandard (k : Type u) [CommRing k] (n : ℕ) :=
  Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin n → k)))

noncomputable section

/-- The standard representation of `GL_n` restricted to its diagonal torus. -/
local instance : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
    (Fin n → k) :=
  Comodule.Corestrict (GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom

/-- The closed fixed points of the diagonal torus of the standard representation of `GL_n`
number exactly `n`. -/
example : {x : ProjectiveStandard k n | x ∈ closedPoints _ ∧
    ∀ g : WithConv (TorusCoord k n →ₐ[k] k),
      (projectivePointTranslation (H := TorusCoord k n) (M := Fin n → k) g).hom x = x}.encard =
      n := by
  classical
  let b := Pi.basisFun k (Fin n)
  let wt (i : Fin n) : TorusChars.{u} n := Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)
  have hb (i : Fin n) : b i ∈ weightSpace k (TorusChars.{u} n) (Fin n → k) (wt i) := by
    apply (DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace _ _ _).le
    simpa only [b, wt, Pi.basisFun_apply] using
      GeneralLinear.single_mem_weightSpace_diagonalTorus (k := k) i
  have hwt : Function.Injective wt := fun _ _ h ↦ ULift.up_injective
    (Finsupp.single_left_injective one_ne_zero (Multiplicative.ofAdd.injective h))
  simpa using b.encard_closedPoints_fixed_eq wt hb hwt

/-- The fixed-point bound applied to the entire projective space of the diagonal torus
of `GL_(n+1)` gives at least `n + 1` points. -/
example : (n : ℕ∞) + 1 ≤ {x : ProjectiveStandard k (n + 1) | x ∈ closedPoints _ ∧
    ∀ g : WithConv (TorusCoord k (n + 1) →ₐ[k] k),
      (projectivePointTranslation (H := TorusCoord k (n + 1)) (M := Fin (n + 1) → k) g).hom x =
        x}.encard := by
  have hd : (n : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.univ : Set (ProjectiveStandard k (n + 1))) := by
    rw [(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq,
      SymmetricAlgebra.topologicalKrullDim_proj_eq_of_finrank_eq_succ (n := n) (by simp)]
  simpa only [Set.mem_univ, true_and] using
    isClosed_univ.add_one_le_encard_fixed_of_le_topologicalKrullDim
      (X := TorusChars.{u} (n + 1)) (fun _ ↦ Set.mapsTo_univ _ _) n hd

end

end Standard

section DimensionZero

variable {k X M : Type u} [Field k] [IsAlgClosed k] [CommGroup X] [Group.FG X]
  [IsMulTorsionFree X] [AddCommGroup M] [Module k M] [Module.Finite k M]
  [Comodule k (MonoidAlgebra k X) M]

/-- At dimension zero the fixed-point bound specializes to the existence of a fixed point. -/
example {Z : Set (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))}
    (hZ : IsClosed Z) (hd : topologicalKrullDim Z = 0)
    (hstable : ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
      Set.MapsTo (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom Z Z) :
    ∃ x ∈ Z, x ∈ closedPoints _ ∧ ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom x = x := by
  have h := hZ.add_one_le_encard_fixed_of_le_topologicalKrullDim hstable 0 (by simp [hd])
  rw [Nat.cast_zero, zero_add, Set.one_le_encard_iff_nonempty] at h
  obtain ⟨x, hx, hxc, hfix⟩ := h
  exact ⟨x, hx, hxc, hfix⟩

end DimensionZero

end TauCeti.Examples.TorusFixedPoints
