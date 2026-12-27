/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange

/-!
# Smooth projective varieties

A *smooth projective variety of dimension `n`* over a field `k` is a scheme `X` over `Spec k`
whose structure morphism is smooth of relative dimension `n` and geometrically integral, and which
is projective over `k`: a closed subscheme over `k` of some projective space `Proj (Sym_k V)`. A
*smooth projective surface* is the case `n = 2`. These are the varieties whose birational
invariants (plurigenera, Hodge numbers of type `(p, 0)`, irregularity) are studied in
`TauCeti.AlgebraicGeometry.Variety.Invariants`.

Over an algebraically closed field geometric integrality is integrality; over an arbitrary field
it is the stronger condition, and it is what makes the constants the only global functions
(`TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral`).

The dimension `n` is determined by `X`: a nonempty scheme smooth of relative dimension `n` over a
field has Krull dimension `n` (`IsSmoothProjectiveVariety.topologicalKrullDim_eq`), and a
geometrically integral scheme is nonempty. So `n` is an `outParam` of the class. A smooth
projective variety is smooth and proper over `k`, by instances, and it is integral and nonempty
(`IsSmoothProjectiveVariety.isIntegral`, `IsSmoothProjectiveVariety.nonempty`).

## Main declarations

* `AlgebraicGeometry.Scheme.IsSmoothProjectiveVariety k X n`: `X` is a smooth projective variety
  of dimension `n` over `k`;
* `AlgebraicGeometry.Scheme.IsSmoothProjectiveSurface k X`: the case `n = 2`;
* `AlgebraicGeometry.Scheme.IsSmoothProjectiveVariety.topologicalKrullDim_eq`: the dimension of
  `X` is `n`;
* `AlgebraicGeometry.Scheme.IsSmoothProjectiveVariety.of_isIso`: the condition transports along
  isomorphisms over `k`;
* `AlgebraicGeometry.Scheme.IsSmoothProjectiveVariety.of_isPullback`: the condition is preserved by
  extension of the base field;
* `TauCeti.SymmetricAlgebra.isSmoothProjectiveVariety_proj`: the projective space `ℙ(V)` with
  `dim V = n + 1` is a smooth projective variety of dimension `n`;
* the instance `(projectiveLine k).IsSmoothProjectiveVariety k 1`: the projective line is a
  smooth projective curve.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Sections II.4 and II.8.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- A scheme `X` over a field `k` is a **smooth projective variety of dimension `n`** if its
structure morphism is smooth of relative dimension `n` and geometrically integral, and `X` is
projective over `k`. The dimension `n` is determined by `X`
(`IsSmoothProjectiveVariety.topologicalKrullDim_eq`). -/
class IsSmoothProjectiveVariety (n : outParam ℕ) : Prop
    extends SmoothOfRelativeDimension n (X ↘ Spec (.of k)), X.IsProjectiveOver k,
      GeometricallyIntegral (X ↘ Spec (.of k))

/-- A **smooth projective surface** over `k`: a smooth projective variety of dimension two. -/
abbrev IsSmoothProjectiveSurface : Prop :=
  X.IsSmoothProjectiveVariety k 2

variable {k X}

/-- A scheme over `k` is a smooth projective variety of dimension `n` exactly when it satisfies the
three defining conditions. -/
theorem isSmoothProjectiveVariety_iff (n : ℕ) :
    X.IsSmoothProjectiveVariety k n ↔ SmoothOfRelativeDimension n (X ↘ Spec (.of k)) ∧
      X.IsProjectiveOver k ∧ GeometricallyIntegral (X ↘ Spec (.of k)) :=
  ⟨fun h ↦ ⟨h.toSmoothOfRelativeDimension, h.toIsProjectiveOver, h.toGeometricallyIntegral⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ @IsSmoothProjectiveVariety.mk k _ X _ n h₁ h₂ h₃⟩

namespace IsSmoothProjectiveVariety

/-- A smooth projective variety is smooth over `k`. -/
instance smooth {n : ℕ} [X.IsSmoothProjectiveVariety k n] : Smooth (X ↘ Spec (.of k)) :=
  SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))

variable (k) in
/-- A smooth projective variety is an integral scheme. -/
theorem isIntegral {n : ℕ} [X.IsSmoothProjectiveVariety k n] : IsIntegral X :=
  GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))

variable (k) in
/-- A smooth projective variety is nonempty. -/
theorem nonempty {n : ℕ} [X.IsSmoothProjectiveVariety k n] : Nonempty X :=
  have := isIntegral k (X := X)
  inferInstance

variable (k) in
/-- **The dimension of a smooth projective variety** of dimension `n` is `n`: the relative
dimension over `k` is the Krull dimension. -/
theorem topologicalKrullDim_eq {n : ℕ} [X.IsSmoothProjectiveVariety k n] :
    topologicalKrullDim X = n :=
  have := nonempty k (X := X)
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k))

/-- **Transport along isomorphisms.** A scheme isomorphic over `k` to a smooth projective variety
of dimension `n` is a smooth projective variety of dimension `n`. -/
theorem of_isIso {n : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (f : X ⟶ Y) [IsIso f]
    [f.IsOver (Spec (.of k))] [Y.IsSmoothProjectiveVariety k n] :
    X.IsSmoothProjectiveVariety k n := by
  refine (isSmoothProjectiveVariety_iff n).2 ⟨?_, IsProjectiveOver.of_isClosedImmersion k f, ?_⟩
  · rw [← comp_over f (Spec (.of k))]
    exact MorphismProperty.RespectsIso.precomp (@SmoothOfRelativeDimension n) f _ inferInstance
  · rw [← comp_over f (Spec (.of k))]
    exact MorphismProperty.RespectsIso.precomp _ f _ inferInstance

/-- **Extension of the base field.** If `X` is a smooth projective variety of dimension `n` over
`k` and `K` is an extension field of `k`, then `Y = X ×_k K` is a smooth projective variety of
dimension `n` over `K`. -/
theorem of_isPullback {n : ℕ} {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [X.IsSmoothProjectiveVariety k n] :
    Y.IsSmoothProjectiveVariety K n :=
  (isSmoothProjectiveVariety_iff n).2
    ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) H inferInstance,
      IsProjectiveOver.of_isPullback H,
      MorphismProperty.of_isPullback (P := @GeometricallyIntegral) H inferInstance⟩

end IsSmoothProjectiveVariety

end AlgebraicGeometry.Scheme

namespace TauCeti.SymmetricAlgebra

universe u

/-- **Projective space is a smooth projective variety**: for a vector space `V` of dimension `n + 1`
over `k`, `ℙ(V) = Proj (Sym V)` is a smooth projective variety of dimension `n`. -/
theorem isSmoothProjectiveVariety_proj {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (hV : Module.finrank k V = n + 1) :
    (Proj (homogeneousSubmodule k V)).IsSmoothProjectiveVariety k n := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  exact (Scheme.isSmoothProjectiveVariety_iff n).2
    ⟨smoothOfRelativeDimension_proj_of_finrank_eq_succ hV, inferInstance, inferInstance⟩

end TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- **The projective line is a smooth projective curve** over every field `k`. -/
instance isSmoothProjectiveVariety : (projectiveLine k).IsSmoothProjectiveVariety k 1 :=
  SymmetricAlgebra.isSmoothProjectiveVariety_proj (by simp)

end TauCeti.AlgebraicGeometry.projectiveLine
