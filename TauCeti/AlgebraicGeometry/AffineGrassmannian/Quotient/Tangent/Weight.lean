/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic

/-!
# Weights of the tangent space of the loop Grassmannian at `t^λ`

Let `D(M) → G` be a homomorphism from a diagonalizable group, presented by
`π : H →ₐc[k] MonoidAlgebra k M`, for instance the inclusion of a split maximal torus, and let `λ`
be a cocharacter of `D(M)`, given by `ψ : M →* Multiplicative ℤ`. The Lie algebra `𝔤` of `G`,
assumed finite projective, is the direct sum of the weight spaces `𝔤_α` of `D(M)`. The tangent space
of `Gr_G` at the class of the loop `t^λ`, which
`TauCeti.HopfAlgebra.loopGrassmannianTangentEquiv` identifies with `Ad(t^λ) Lie(G)(t⁻¹R[t⁻¹])`, is
the sum over the characters `α` of the submodules
`t^(⟨α, λ⟩ - 1) R[t⁻¹] ⊗ 𝔤_α`. The sum is direct by `TauCeti.Bialgebra.iSupIndep_tangentTensor`. The
group `D(M)` fixes the class of `t^λ` and acts on the summand of `α` through `α`.

## Main results

* `TauCeti.Bialgebra.adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup`: the weight
  decomposition.
* `TauCeti.HopfAlgebra.smul_loopGrassmannianClass_loopPoint`: `D(M)` fixes the class of `t^λ`.
* `TauCeti.HopfAlgebra.smul_loopGrassmannianDeformation_loopPoint`: the action of `D(M)` on the
  deformations of the class of `t^λ`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.1.7, for `G` split over an algebraically closed
  field.
-/

public section

open Opposite WithConv TrivSqZeroExt
open scoped LaurentSeries DualNumber TensorProduct

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

open Derivation _root_.TauCeti.LaurentSeries

universe u v w x

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {M : Type w} [CommGroup M] (π : H →ₐc[k] MonoidAlgebra k M) (ψ : M →* Multiplicative ℤ)

/-- The loop `t^λ` of a cocharacter `λ` of `D(M)` is the image of a loop of `D(M)`. -/
private theorem mapDomain_loopPoint_id (R : Type x) [CommRing R] [Algebra k R] :
    BialgHom.mapDomain π
      (Cocharacter.loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) =
    Cocharacter.loopPoint R (π.cocharacter ψ) := by
  rw [Cocharacter.mapDomain_loopPoint, BialgHom.cocharacter_id_comp]

/-- **The group `D(M)` fixes the class of `t^λ`**: a point `s` of `D(M)` over `R`, regarded as a
constant loop, commutes with `t^λ` and is positive. -/
theorem HopfAlgebra.smul_loopGrassmannianClass_loopPoint {R : Type u} [CommRing R] [Algebra k R]
    (s : WithConv (MonoidAlgebra k M →ₐ[k] R)) :
    AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π s) •
        HopfAlgebra.loopGrassmannianClass (Cocharacter.loopPoint R (π.cocharacter ψ)) =
      HopfAlgebra.loopGrassmannianClass (Cocharacter.loopPoint R (π.cocharacter ψ)) := by
  rw [HopfAlgebra.smul_loopGrassmannianClass, eq_comm, HopfAlgebra.loopGrassmannianClass_eq_iff,
    ← mapDomain_loopPoint_id, ← BialgHom.mapDomain_mapValue_apply, ← map_mul, mul_comm, map_mul,
    inv_mul_cancel_left]
  intro h n hn
  simp [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]

section Weight

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]

/-- **Weights of the tangent space at `t^λ`.** The submodule `Ad(t^λ) Lie(G)(t⁻¹R[t⁻¹])` is
the sum of the submodules `t^(⟨α, λ⟩ - 1) R[t⁻¹] ⊗ 𝔤_α` over the characters `α`. -/
theorem Bialgebra.adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup (R : Type x)
    [CommRing R] [Algebra k R] :
    Bialgebra.adTangentValuedIn (Cocharacter.loopPoint R (π.cocharacter ψ))
        (principalPartSubmodule k R 0) =
      ⨆ α, Bialgebra.tangentTensor (principalPartSubmodule k R (DiagonalizableGroup.pairing α ψ))
        (adjointWeightSpace π α) := by
  rw [← mapDomain_loopPoint_id, Bialgebra.adTangentValuedIn_mapDomain_eq_iSup]
  refine iSup_congr fun α ↦ congrArg (Bialgebra.tangentTensor · _) ?_
  have h := congrArg Units.val (DiagonalizableGroup.pointsMulEquiv_loopPoint (k := k) R ψ α)
  rw [DiagonalizableGroup.pointsMulEquiv_apply, DiagonalizableGroup.charOfPoint_apply_coe,
    val_unitX_zpow] at h
  rw [h]
  -- Multiplication by `t^n` carries `P_0` onto `P_n`.
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf ↦ ?_) fun f hf ↦ ?_
  · simpa using hf
  · refine ⟨f * HahnSeries.single (-DiagonalizableGroup.pairing α ψ) 1, by simpa using hf, ?_⟩
    simp [mul_assoc]

/-- **The group `D(M)` acts on the `α`-part of the tangent space at `t^λ` through `α`.** For
`ξ ∈ 𝔤_α`, a point `s` of `D(M)` over `R` sends the deformation of the class of `t^λ` by `f ⊗ ξ` to
its deformation by `α(s) f ⊗ ξ`. -/
theorem HopfAlgebra.smul_loopGrassmannianDeformation_loopPoint {R : Type u} [CommRing R]
    [Algebra k R] (s : WithConv (MonoidAlgebra k M →ₐ[k] R)) (f : R⸨X⸩) {α : M}
    {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)} (hξ : ξ ∈ adjointWeightSpace π α) :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R))
          (AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π s)) •
        HopfAlgebra.loopGrassmannianDeformation
          (HopfAlgebra.loopGrassmannianClass (Cocharacter.loopPoint R (π.cocharacter ψ)))
          (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) =
      HopfAlgebra.loopGrassmannianDeformation
        (HopfAlgebra.loopGrassmannianClass (Cocharacter.loopPoint R (π.cocharacter ψ)))
        (tangentScalarExtensionEquiv ((s.ofConv (MonoidAlgebra.single α 1) • f) ⊗ₜ[k] ξ)) := by
  rw [HopfAlgebra.smul_loopGrassmannianDeformation, smul_loopGrassmannianClass_loopPoint,
    ← BialgHom.mapDomain_mapValue_apply, adDerivation_tmul_of_mem_adjointWeightSpace π _ f hξ,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    Algebra.smul_def, mul_comm]

end Weight

end TauCeti
