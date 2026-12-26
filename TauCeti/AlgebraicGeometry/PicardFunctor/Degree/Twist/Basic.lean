/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Twist
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
import TauCeti.AlgebraicGeometry.Fibers.BaseChange

/-!
# Pointwise degrees of twists of relative Picard representatives

The residue-fibre degree of an integer power twist on a proper curve of dimension at most one
is determined by the representative degree whenever the chosen residue fibre is integral.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped PullbackFirstProjection

universe u

noncomputable section

variable {k : Type u} [Field k]
  {C : Scheme.{u}} [C.Over (Spec (.of k))]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
variable [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]

/-- On an integral residue fibre of a test scheme over `k`, the twist by `A^⊗n`
of a family of line bundles on a proper scheme of dimension at most one has degree
equal to its representative Picard degree plus `n * deg(A)`. -/
theorem InvertibleSheaf.eulerDegree_fiber_twist_eq_relativePicardFppfSheafDegree_add_mul
    {T : Over (Spec (.of k))} (L : InvertibleSheaf (Limits.pullback T.hom c))
    (A : InvertibleSheaf C) (n : ℤ) (t : T.left)
    [IsIntegral ((Limits.pullback.fst T.hom c).fiber t)] :
    let π := Limits.pullback.fst T.hom c
    letI := π.fiberOverSpecResidueField t
    let M := L.tensorProduct ((pullback (Limits.pullback.snd T.hom c)).obj (A.tensorZPow n))
    ((pullback (π.fiberι t)).obj M).eulerDegree
        (T.left.residueField t) =
      relativePicardFppfSheafDegree c ((relativePicardToFppfSheaf c).app (op T)
        (relativePicardAddPresheafMk c (op T) (LineBundleClass.mk L))) t + n * A.eulerDegree k := by
  let : T.left.Over (Spec (.of k)) := ⟨T.hom⟩
  let K := T.left.residueField t
  let π := Limits.pullback.fst T.hom c
  let := π.fiberOverSpecResidueField t
  have H : IsPullback (π.fiberι t ≫ Limits.pullback.snd T.hom c)
      (π.fiberToSpecResidueField t) c (Spec.algebraMap k K) :=
    Scheme.Hom.isPullback_fiber_pullback_fst_over_spec c t
  dsimp only
  rw [← eulerDegree_fiber_eq_relativePicardFppfSheafDegree c (T := T) L t]
  simp only [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, LineBundleClass.mk_tensorZPow,
    LineBundleClass.pullback_comp]
  exact LineBundleClass.eulerDegree_mul_pullback_zpow _ H _ n

end

end TauCeti.AlgebraicGeometry
