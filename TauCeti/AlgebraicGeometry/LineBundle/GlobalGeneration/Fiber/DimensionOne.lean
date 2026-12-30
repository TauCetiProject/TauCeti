/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.DimensionOne
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Vanishing of `H¹` of powers on a fibre of dimension at most one

Let `f : X ⟶ S` be a morphism of finite type with affine diagonal, for instance a separated one,
and `s` a point of `S` whose fibre has dimension at most one. If an invertible sheaf `L` on `X` is
globally generated on the fibre with vanishing `H¹`, then all its positive powers have vanishing
`H¹` on the fibre. The fibre is a Noetherian scheme with affine diagonal, so this is
`IsGloballyGenerated.subsingleton_cohomology_one_tensorPow`, in the namespace
`TauCeti.AlgebraicGeometry.InvertibleSheaf`, for the restriction of `L`.

## Main result

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.subsingleton_cohomology_one_fiber_tensorPow`: the
  vanishing of `H¹` on the fibre for the positive powers of `L`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.2.7, for the vanishing
  of `H²` that makes `H¹` right exact.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)

/-- **`H¹` of the powers of an invertible sheaf on a fibre of dimension at most one.** Let
`f : X ⟶ S` be a morphism of finite type with affine diagonal and `s` a point of `S` such that the
fibre `X_s` has dimension at most one. If the restriction of `L` to `X_s` is globally generated with
vanishing `H¹`, then the restriction of `Lⁿ` has vanishing `H¹` for every `n ≥ 1`. -/
theorem subsingleton_cohomology_one_fiber_tensorPow [LocallyOfFiniteType f] [QuasiCompact f]
    [IsAffineHom (pullback.diagonal f)] {s : S} (hs : topologicalKrullDim (f.fiber s) ≤ 1)
    (hgen : ((pullback (f.fiberι s)).obj L).IsGloballyGenerated)
    (h₁ : Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) 1))
    {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (Cohomology
      ((Scheme.Modules.pullback (f.fiberι s)).obj (TauCeti.tensorPow L n).obj) 1) := by
  have : IsNoetherian (f.fiber s) := isNoetherian_of_finiteType (f.fiberToSpecResidueField s)
  have : IsAffineHom (pullback.diagonal (f.fiberToSpecResidueField s)) :=
    IsAffineHom.diagonal_of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
  have := (f.fiberToSpecResidueField s).isAffineHom_diagonal_terminal_from
  let N := (pullback (f.fiberι s)).obj L
  have : Subsingleton (Cohomology N.obj 1) := by simpa only [N, pullback_obj_obj] using h₁
  have hN := hgen.subsingleton_cohomology_one_tensorPow hs hn
  rw [tensorPow_obj] at hN ⊢
  exact (subsingleton_cohomology_congr
    (pullbackTensorPowIsoOfIso (f.fiberι s) (Iso.refl N) n) 1).mpr hN

end TauCeti.AlgebraicGeometry.InvertibleSheaf
