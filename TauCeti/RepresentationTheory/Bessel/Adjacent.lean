/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Bessel.Basic
public import TauCeti.RepresentationTheory.Smooth.Dual.Tprod
public import TauCeti.RepresentationTheory.Tensor.External

/-!
# The smooth-dual description of the adjacent Bessel model

For a framed Hermitian pair of codimension one, the Bessel subgroup is the graph of
the smaller unitary group in the product and the Bessel character is trivial.
For a representation of the larger group whose restriction is smooth, currying
identifies Bessel functionals with intertwiners from that restriction to the smooth
contragredient of the smaller representation. This is the restriction-Hom
description of the algebraic model used at nonarchimedean places.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §§12, 14.
-/

public section

open Representation TensorProduct

namespace TauCeti.SignedHermitianSpace.RelevantFrame

variable {K W V : Type*} [CommRing K] {σ : K →+* K} [RingHomInvPair σ σ]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} (f : RelevantFrame HW HV i 0)
  {k X Y : Type*} [CommSemiring k] [AddCommMonoid X] [Module k X]
  [AddCommMonoid Y] [Module k Y]
  (πV : Representation k HV.form.isometryGroup X)
  (πW : Representation k HW.form.isometryGroup Y) (ψ : AddChar K kˣ)

variable [TopologicalSpace HW.form.isometryGroup] [SeparatelyContinuousMul HW.form.isometryGroup]
  [IsSmooth (πV.comp f.unitaryEmbedding)]

/-- For a codimension-one frame, currying gives a linear equivalence from Bessel functionals to
intertwiners from the restricted larger representation to the smooth dual of the smaller one. -/
noncomputable def besselModelEquivSmoothDual :
    IntertwiningMap ((πV.externalTensor πW).comp f.besselEmbedding)
        (ofLinearCharacter (f.besselCharacter ψ)) ≃ₗ[k]
      IntertwiningMap (πV.comp f.unitaryEmbedding) πW.smoothDual :=
  let projection := SemidirectProduct.rightHom (φ := f.besselAction)
  let sourceEquiv : Representation.Equiv ((πV.externalTensor πW).comp f.besselEmbedding)
      ((tprod (πV.comp f.unitaryEmbedding) πW).comp projection) := Representation.Equiv.ofEq (by
    ext p : 1
    have hp : (p.left : HV.form.isometryGroup) = 1 :=
      Subgroup.mem_bot.mp (f.besselUnipotent_eq_bot ▸ p.left.property)
    simp [projection, hp, SemidirectProduct.rightHom_eq_right])
  let characterEquiv : Representation.Equiv (ofLinearCharacter (f.besselCharacter ψ))
      ((trivial k HW.form.isometryGroup k).comp projection) := Representation.Equiv.ofEq (by
    rw [f.besselCharacter_eq_one ψ, ofLinearCharacter_one]
    ext p : 1
    rfl)
  sourceEquiv.intertwiningMapCongr characterEquiv ≪≫ₗ
    (IntertwiningMap.resLinearEquivOfSurjective projection
      SemidirectProduct.rightHom_surjective).symm ≪≫ₗ
    IntertwiningMap.currySmoothDualEquiv (πV.comp f.unitaryEmbedding) πW

/-- Currying evaluates the original Bessel functional on the given pure tensor. -/
@[simp]
theorem besselModelEquivSmoothDual_apply_apply
    (l : IntertwiningMap ((πV.externalTensor πW).comp f.besselEmbedding)
      (ofLinearCharacter (f.besselCharacter ψ))) (x : X) (y : Y) :
    (f.besselModelEquivSmoothDual πV πW ψ l x : Module.Dual k Y) y = l (x ⊗ₜ y) := by
  simp [besselModelEquivSmoothDual]

/-- The inverse equivalence evaluates the smooth linear form on the second tensor factor. -/
@[simp]
theorem besselModelEquivSmoothDual_symm_apply_tmul
    (T : IntertwiningMap (πV.comp f.unitaryEmbedding) πW.smoothDual) (x : X) (y : Y) :
    (f.besselModelEquivSmoothDual πV πW ψ).symm T (x ⊗ₜ y) = (T x : Module.Dual k Y) y := by
  rw [← besselModelEquivSmoothDual_apply_apply, LinearEquiv.apply_symm_apply]

/-- Pulling a Bessel functional back along a tensor of intertwiners corresponds to
precomposing by the larger intertwiner and postcomposing by the smaller one's smooth transpose. -/
theorem besselModelEquivSmoothDual_comp_externalTensor
    {X' Y' : Type*} [AddCommMonoid X'] [Module k X'] [AddCommMonoid Y'] [Module k Y']
    {πV' : Representation k HV.form.isometryGroup X'}
    {πW' : Representation k HW.form.isometryGroup Y'}
    [IsSmooth (πV'.comp f.unitaryEmbedding)]
    (u : IntertwiningMap πV' πV) (v : IntertwiningMap πW' πW)
    (l : IntertwiningMap ((πV.externalTensor πW).comp f.besselEmbedding)
      (ofLinearCharacter (f.besselCharacter ψ))) :
    f.besselModelEquivSmoothDual πV' πW' ψ
        (l.comp ((u.externalTensor v).res f.besselEmbedding)) =
      v.smoothDualMap.comp
        ((f.besselModelEquivSmoothDual πV πW ψ l).comp (u.res f.unitaryEmbedding)) := by
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.ext fun y ↦ ?_))
  simp

end TauCeti.SignedHermitianSpace.RelevantFrame
