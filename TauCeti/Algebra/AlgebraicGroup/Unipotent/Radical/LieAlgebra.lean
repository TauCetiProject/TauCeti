/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import Mathlib.Algebra.Lie.TraceForm
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Differential
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.Lie.TraceForm

/-!
# The Lie algebra of the unipotent radical of a closed subgroup

Let `C` be a closed subgroup of an affine group `G` of finite type over a field, and `U` its
unipotent radical. The Lie algebra of `U` acts nilpotently on the Lie algebra of `G`, because `U` is
unipotent, and it is an ideal of the Lie algebra of `C`, because `U` is normal in `C`. So it is
orthogonal to the Lie algebra of `C` for the Killing form of the Lie algebra of `G`.

## Main results

* `TauCeti.HopfIdeal.quotientLieHom_mem_lieSubalgebra_unipotentRadical_iff`: the Lie algebra of the
  unipotent radical of `C` is an ideal of the Lie algebra of `C`.
* `TauCeti.HopfIdeal.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical`: the Lie algebra of
  the unipotent radical of a closed subgroup is orthogonal to the Lie algebra of that subgroup.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §§4 and 6.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The Lie algebra of the unipotent radical of `C` is an ideal of the Lie algebra of `C`.** A
tangent vector of `C` is tangent to the unipotent radical of `C`, inside the ambient group, exactly
when it lies in the Lie ideal of the unipotent radical of `C`. -/
theorem quotientLieHom_mem_lieSubalgebra_unipotentRadical_iff (C : HopfIdeal k H)
    (z : Derivation k (FiniteTypeCommHopfAlgCat.quotient H C) (Bialgebra.CounitAlgebra k
      (FiniteTypeCommHopfAlgCat.quotient H C) k)) :
    C.quotientLieHom (B := k) z ∈ C.unipotentRadical.lieSubalgebra (B := k) ↔
      z ∈ (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H C)).lieIdeal (B := k) := by
  have hC : C.unipotentRadical = (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient H C)).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H.obj C).hom (CommHopfAlgCat.mkQuotient_surjective _ _) := by
    ext a
    rw [mem_unipotentRadical, mem_comapOfSurjective]
  rw [quotientLieHom_apply, hC, IsNormal.mem_lieIdeal_iff, ← mem_lieSubalgebra_iff]
  exact derivationComp_mem_lieSubalgebra_comapOfSurjective_iff
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal _)
    (CommHopfAlgCat.mkQuotient H.obj C).hom (CommHopfAlgCat.mkQuotient_surjective _ _) z

/-- **The unipotent radical of a closed subgroup is orthogonal to that subgroup for the Killing
form** of the Lie algebra of the ambient group. The Lie algebra of the unipotent radical is an
ideal of the Lie algebra of the subgroup that acts nilpotently. -/
theorem killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical (C : HopfIdeal k H)
    {x y : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : Derivation.cotangentDualLieEquiv x ∈ C.unipotentRadical.lieSubalgebra (B := k))
    (hy : Derivation.cotangentDualLieEquiv y ∈ C.lieSubalgebra (B := k)) :
    killingForm k (Module.Dual k (Bialgebra.CotangentSpace k H)) x y = 0 := by
  let φ := (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm.toLieHom.comp
    (C.quotientLieHom (B := k))
  have hφ (z) : Derivation.cotangentDualLieEquiv (φ z) = C.quotientLieHom (B := k) z :=
    LieEquiv.apply_symm_apply _ _
  have hxC : Derivation.cotangentDualLieEquiv x ∈ C.lieSubalgebra (B := k) :=
    lieSubalgebra_antitone (B := k) C.le_unipotentRadical hx
  rw [lieSubalgebra_eq_range] at hy hxC
  obtain ⟨y', hy'⟩ := hy
  obtain ⟨x', hx'⟩ := hxC
  obtain rfl : φ x' = x := (LieEquiv.symm_apply_eq _).mpr hx'
  obtain rfl : φ y' = y := (LieEquiv.symm_apply_eq _).mpr hy'
  rw [hφ] at hx
  refine LieIdeal.traceForm_map_eq_zero_of_forall_isNilpotent _ φ (fun z hz ↦ ?_)
    ((C.quotientLieHom_mem_lieSubalgebra_unipotentRadical_iff x').mp hx) y'
  -- The adjoint action of `φ z` is the differential of the adjoint representation.
  let _ : Comodule k H (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    Derivation.adjointComodule
  have hact : LieModule.toEnd k _ (Module.Dual k (Bialgebra.CotangentSpace k H)) (φ z) =
      Comodule.differential (R := k) (H := H) (C.quotientLieHom (B := k) z) :=
    LinearMap.ext fun v ↦ by
      rw [LieModule.toEnd_apply_apply, Derivation.differential_adjointComodule, ← hφ,
        LieEquiv.symm_apply_apply]
  rw [hact]
  exact isNilpotent_differential_of_mem_lieSubalgebra
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      C.smoothUnipotent_unipotentRadical).2
    ((C.quotientLieHom_mem_lieSubalgebra_unipotentRadical_iff z).mpr hz)

end TauCeti.HopfIdeal
