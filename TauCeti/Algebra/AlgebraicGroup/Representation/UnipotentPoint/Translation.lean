/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Unipotent points and right translation

Let `G` be an affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let `g`
be a `k`-valued point of `G`. The point is unipotent (`TauCeti.HopfAlgebra.IsUnipotentPoint`) when
it acts unipotently on every finitely generated comodule. It is locally unipotent when every
function on `G` is killed by a power of `ρ_g - 1`, where `ρ_g` is right translation by `g`. This
file proves that the two conditions are equivalent when `H` is a projective `k`-module, in
particular over a field. So, when `H` is moreover a
`ℚ`-algebra, the logarithm
`TauCeti.HopfAlgebra.logPoint`, which is defined for locally unipotent points, is defined for every
unipotent point.

For a unipotent point `g` with values in a commutative `k`-algebra `A`, right translation by `g` on
the base change `A ⊗ H` is locally unipotent, again if `H` is projective.

## Main results

In the namespace `TauCeti.HopfAlgebra`:

* `isUnipotentPoint_of_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  a locally unipotent point is unipotent, over every commutative ring.
* `isUnipotentPoint_iff_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  if `H` is a projective module over the base ring, the two conditions are equivalent.
* `IsUnipotentPoint.exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero`: right
  translation by a unipotent point with values in an algebra is locally unipotent on the base
  change.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace HopfAlgebra

variable {k H : Type*}

/-- **A locally unipotent point is unipotent**, over every commutative ring: if every function is
killed by a power of `ρ_g - 1`, then `g` acts unipotently on every finitely generated comodule. -/
theorem isUnipotentPoint_of_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero
    [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0) :
    IsUnipotentPoint g := by
  rw [isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one]
  refine fun M ↦ (Comodule.isNilpotent_endOfPoint_sub_one_iff g).2
    (Module.End.isNilpotent_iff_of_finite.mpr fun m ↦ ?_)
  -- The coaction embeds `M` in `M ⊗ H` and intertwines the action of `g` with `id ⊗ ρ_g`.
  have h (y : M) : Comodule.coact (R := k) (C := H)
      (Comodule.basePointsRepresentation (H := H) M g y) =
        (rightTranslationAlgHom g).toLinearMap.lTensor M (Comodule.coact y) := by
    rw [Comodule.basePointsRepresentation_apply_eq_tensorComponent,
      ← Comodule.coactComponent_apply, Comodule.coact_coactComponent]
    congr 2
    ext x
    simp [rightTranslationAlgHom_apply_eq_tensorComponent]
  obtain ⟨n, hn⟩ := LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero M hg
    (Comodule.coact (R := k) (C := H) m)
  exact ⟨n, Comodule.coact_injective (R := k) (C := H) (by
    rw [Module.End.map_pow_sub_one_apply _ h, hn, map_zero])⟩

/-- **If the coordinate algebra is projective, a point is unipotent exactly when it is locally
unipotent**: it acts unipotently on every finitely generated comodule if and only if every function
on the group is killed by a power of `ρ_g - 1`, where `ρ_g` is right translation by `g`. Over a
field, the coordinate algebra is always projective. -/
theorem isUnipotentPoint_iff_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero
    [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [Module.Projective k H]
    {g : WithConv (H →ₐ[k] k)} :
    IsUnipotentPoint g ↔
      ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0 := by
  refine ⟨fun hg x ↦ ?_,
    isUnipotentPoint_of_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero⟩
  obtain ⟨n, hn⟩ := hg.exists_pow_endOfPoint_sub_one_apply_eq_zero H (1 ⊗ₜ[k] x)
  have h : TensorProduct.lid k H (((Comodule.endOfPoint H g.ofConv - 1) ^ n) (1 ⊗ₜ[k] x)) =
      ((Comodule.basePointsRepresentation (H := H) H g - 1) ^ n)
        (TensorProduct.lid k H (1 ⊗ₜ[k] x)) :=
    Module.End.map_pow_sub_one_apply (TensorProduct.lid k H)
      (Comodule.lid_endOfPoint (M := H) g) n _
  rw [hn, map_zero, TensorProduct.lid_tmul, one_smul,
    Comodule.basePointsRepresentation_self_eq_rightTranslationAlgHom] at h
  exact ⟨n, h.symm⟩

/-- **Right translation by a unipotent point is locally unipotent**, for a point `g` with values in
a commutative algebra `A` and a projective coordinate algebra: a power of `ρ_g - 1` annihilates each
element of the base change `A ⊗ H`. -/
theorem IsUnipotentPoint.exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero
    [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [Module.Projective k H] {A : Type*}
    [CommRing A] [Algebra k A] {g : WithConv (H →ₐ[k] A)} (hg : IsUnipotentPoint g)
    (x : A ⊗[k] H) :
    ∃ n : ℕ, (((rightTranslationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := A) g)).toLinearMap - 1) ^ n) x = 0 := by
  have h := hg.exists_pow_endOfPoint_sub_one_apply_eq_zero H x
  rw [← Comodule.basePointsRepresentation_baseChangePointsMulEquiv, Comodule.baseChange_self] at h
  rwa [← Comodule.basePointsRepresentation_self_eq_rightTranslationAlgHom]

end HopfAlgebra

end TauCeti
