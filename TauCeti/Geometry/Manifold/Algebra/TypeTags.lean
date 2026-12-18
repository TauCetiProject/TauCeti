/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smooth algebraic structures on additive and multiplicative type tags

The type tags retain the topology, atlas and smooth structure of their original carrier.
Smooth addition, negation and additive actions become smooth multiplication, inversion and
multiplicative actions on `Multiplicative`, and the reverse transfer equips `Additive` with its
additive Lie-group and smooth-action structures. Smooth addition also makes the translation action
`g • x = toAdd g + x` of `Multiplicative M` on `M` smooth. The transfers preserve the field, models
with corners, universes and regularity. On `Multiplicative E` for a normed space `E`, manifold
derivatives are ordinary derivatives read through `ofAdd`
(`Multiplicative.mfderiv_apply_eq_fderiv_apply`, `Multiplicative.mvfderiv_apply_eq_smul_deriv`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 7,
  Example 7.3(f), pp.151–152, for vector spaces viewed as additive Lie groups.
* Mathlib, `Geometry/Manifold/Algebra/LieGroup.lean` and `Geometry/Manifold/Algebra/SMul.lean`,
  for the smooth algebraic structures.
-/

public section

open scoped Manifold ContDiff

universe u v w u' v' w'

namespace Multiplicative

/-- The type tag retains the original charts. -/
instance chartedSpace {H : Type v} [TopologicalSpace H]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace H (Multiplicative M) :=
  inferInstanceAs (ChartedSpace H M)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The type tag retains the original smooth structure at the same regularity. -/
instance isManifold [IsManifold I n M] : IsManifold I n (Multiplicative M) :=
  inferInstanceAs (IsManifold I n M)

/-- Smooth addition is smooth multiplication on the multiplicative type tag. -/
instance contMDiffMul [Add M] [ContMDiffAdd I n M] : ContMDiffMul I n (Multiplicative M) where
  contMDiff_mul := contMDiff_add (I := I) (n := n) (G := M)

/-- An additive Lie group is a multiplicative Lie group after changing its type tag. -/
instance lieGroup [AddGroup M] [LieAddGroup I n M] : LieGroup I n (Multiplicative M) where
  contMDiff_inv := contMDiff_neg (I := I) (n := n) (G := M)

/-- Forgetting the type tag is smooth, since the type tag retains the original charts. -/
theorem contMDiff_toAdd : ContMDiff I I n (toAdd : Multiplicative M → M) :=
  contMDiff_id

/-- A `C^n` additive action becomes a `C^n` multiplicative action of `Multiplicative M`. -/
instance contMDiffSMul {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type v'} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {P : Type w'} [TopologicalSpace P] [ChartedSpace H' P] [VAdd M P]
    [ContMDiffVAdd I I' n M P] : ContMDiffSMul I I' n (Multiplicative M) P where
  contMDiff_smul := contMDiff_vadd (I := I) (I' := I') (n := n) (G := M) (M := P)

/-- An additive action by `C^n` maps becomes a multiplicative action of `Multiplicative Γ` by `C^n`
maps. -/
instance contMDiffConstSMul {Γ : Type*} [VAdd Γ M] [ContMDiffConstVAdd I n Γ M] :
    ContMDiffConstSMul I n (Multiplicative Γ) M where
  contMDiff_const_smul γ := contMDiff_const_vadd (I := I) (n := n) γ.toAdd

/-- Smooth addition makes the action of `Multiplicative M` on `M` by translations,
`g • x = toAdd g + x`, smooth. -/
instance contMDiffSMulSelf [Add M] [ContMDiffAdd I n M] :
    ContMDiffSMul I I n (Multiplicative M) M where
  contMDiff_smul := contMDiff_add (I := I) (n := n) (G := M)

section Deriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On `Multiplicative E`, which keeps the charts of `E` (`Multiplicative.chartedSpace`), the
manifold derivative of `f` at `g` is the ordinary derivative of `f ∘ ofAdd` at `g.toAdd`. -/
theorem mfderiv_apply_eq_fderiv_apply (f : Multiplicative E → F) (g : Multiplicative E)
    (v : TangentSpace 𝓘(𝕜, E) g) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f g v = fderiv 𝕜 (fun x : E ↦ f (ofAdd x)) g.toAdd (@id E v) :=
  -- The charts of `Multiplicative E` are those of `E`, so `mfderiv` of `f` at `g` is by definition
  -- `mfderiv` of `f ∘ ofAdd` at `g.toAdd` on the normed space `E`.
  congrArg (fun L : E →L[𝕜] F ↦ L v)
    (_root_.mfderiv_eq_fderiv (𝕜 := 𝕜) (f := fun x : E ↦ f (ofAdd x)) (x := g.toAdd))

/-- The version of `mfderiv_apply_eq_fderiv_apply` with a multiplicative target: for
`f : Multiplicative E → Multiplicative F`, the manifold derivative of `f` at `g` is the ordinary
derivative of `toAdd ∘ f ∘ ofAdd` at `g.toAdd`. -/
theorem mfderiv_apply_eq_fderiv_apply_multiplicative (f : Multiplicative E → Multiplicative F)
    (g : Multiplicative E) (v : TangentSpace 𝓘(𝕜, E) g) :
    (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f g v : F) =
      fderiv 𝕜 (fun x : E ↦ (f (ofAdd x)).toAdd) g.toAdd (@id E v) :=
  -- As in `mfderiv_apply_eq_fderiv_apply`, both charts are those of `E`.
  mfderiv_apply_eq_fderiv_apply (fun x ↦ (f x).toAdd) g v

/-- On `Multiplicative 𝕜`, the manifold derivative of `f` at `g` along `v` is `v` times the
ordinary derivative of `f ∘ ofAdd` at `g.toAdd`. -/
theorem mvfderiv_apply_eq_smul_deriv (f : Multiplicative 𝕜 → F) (g : Multiplicative 𝕜)
    (v : TangentSpace 𝓘(𝕜) g) :
    mvfderiv 𝓘(𝕜) f g v = @id 𝕜 v • deriv (fun x : 𝕜 ↦ f (ofAdd x)) g.toAdd := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_apply_eq_fderiv_apply,
    fderiv_eq_smul_deriv]
  exact NormedSpace.fromTangentSpace_apply _ _

end Deriv

end Multiplicative

namespace Additive

/-- The type tag retains the original charts. -/
instance chartedSpace {H : Type v} [TopologicalSpace H]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace H (Additive M) :=
  inferInstanceAs (ChartedSpace H M)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The type tag retains the original smooth structure at the same regularity. -/
instance isManifold [IsManifold I n M] : IsManifold I n (Additive M) :=
  inferInstanceAs (IsManifold I n M)

/-- Smooth multiplication is smooth addition on the additive type tag. -/
instance contMDiffAdd [Mul M] [ContMDiffMul I n M] : ContMDiffAdd I n (Additive M) where
  contMDiff_add := contMDiff_mul (I := I) (n := n) (G := M)

/-- A multiplicative Lie group is an additive Lie group after changing its type tag. -/
instance lieAddGroup [Group M] [LieGroup I n M] : LieAddGroup I n (Additive M) where
  contMDiff_neg := contMDiff_inv (I := I) (n := n) (G := M)

/-- A `C^n` multiplicative action becomes a `C^n` additive action of `Additive M`. -/
instance contMDiffVAdd {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type v'} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {P : Type w'} [TopologicalSpace P] [ChartedSpace H' P] [SMul M P]
    [ContMDiffSMul I I' n M P] : ContMDiffVAdd I I' n (Additive M) P where
  contMDiff_vadd := contMDiff_smul (I := I) (I' := I') (n := n) (G := M) (M := P)

/-- A multiplicative action by `C^n` maps becomes an additive action of `Additive Γ` by `C^n`
maps. -/
instance contMDiffConstVAdd {Γ : Type*} [SMul Γ M] [ContMDiffConstSMul I n Γ M] :
    ContMDiffConstVAdd I n (Additive Γ) M where
  contMDiff_const_vadd γ := contMDiff_const_smul (I := I) (n := n) γ.toMul

end Additive
