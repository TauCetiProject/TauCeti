/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.Differential
public import TauCeti.AlgebraicGeometry.TangentSpace.FormalCurve.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.ResidueField

/-!
# Formal curves in affine schemes

Let `A` be an algebra over a field `k`, and let `ρ : A →ₐ[k] k` be a `k`-rational point of
`Spec A`. A formal curve through it is a `k`-algebra homomorphism `φ : A → k⟦X⟧` with constant
coefficient `ρ`, and its derivative takes the differential at `ρ` of a function `a` to the linear
coefficient of `φ a`. This is how the curve span of an affine scheme given by equations is
computed: the curves are the tuples of power series that satisfy the equations.

## Main declarations

* `AlgHom.curveDerivative_kernelPointDifferential`: the derivative of a formal curve takes the
  differential of `a` to the linear coefficient of the image of `a`.
* `TauCeti.AlgebraicGeometry.mem_formalCurveDerivatives_kernelPoint_iff`: the derivatives of formal
  curves at `ρ`, in terms of homomorphisms `A → k⟦X⟧`.
* `TauCeti.AlgebraicGeometry.exists_mem_formalCurveDerivatives_kernelPoint`: every homomorphism
  `A → k⟦X⟧` with constant coefficient `ρ` has a derivative.
* `TauCeti.AlgebraicGeometry.formalCurveSpan_kernelPoint_eq_top`: if `A` is formally smooth over
  `k`, the curve span at `ρ` is the whole tangent space.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing PowerSeries

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] (ρ : A →ₐ[k] k)

/-- A `k`-algebra homomorphism `φ : A → k⟦X⟧` with constant coefficient `ρ` extends to the local
ring of `Spec A` at `ρ`. -/
private theorem exists_algHom_stalk_comp_eq (φ : A →ₐ[k] k⟦X⟧)
    (hφ : ∀ a, constantCoeff (φ a) = ρ a) :
    ∃ ψ : (Spec (.of A)).presheaf.stalk ρ.kernelPoint →ₐ[k] k⟦X⟧,
      ψ.comp (StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint) = φ := by
  let x : Spec (.of A) := ρ.kernelPoint
  let i := StructureSheaf.toStalkAlgHom k (.of A) x
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsLocalization x.asIdeal.primeCompl ((Spec (.of A)).presheaf.stalk x) :=
    StructureSheaf.isLocalization_atPrime_stalk_Spec (.of A) x
  have hi (a : A) : algebraMap A ((Spec (.of A)).presheaf.stalk x) a = i a := by
    rw [StructureSheaf.coe_toStalkAlgHom, ← StructureSheaf.algebraMap_stalk_Spec_apply]
  have hunit (s : x.asIdeal.primeCompl) : IsUnit ((φ : A →+* k⟦X⟧) s) := by
    refine isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_)
    rw [RingHom.coe_coe, hφ]
    exact fun h0 ↦ s.property
      ((SetLike.ext_iff.mp ρ.kernelPoint_asIdeal (s : A)).mpr (RingHom.mem_ker.mpr h0))
  have : IsScalarTower k A ((Spec (.of A)).presheaf.stalk x) :=
    StructureSheaf.isScalarTower_stalk_Spec k (.of A) x
  refine ⟨IsLocalization.liftAlgHom (M := x.asIdeal.primeCompl) (f := φ) hunit,
    AlgHom.ext fun a ↦ ?_⟩
  rw [AlgHom.comp_apply, ← hi]
  exact (IsLocalization.liftAlgHom_apply (hf := hunit) _).trans (IsLocalization.lift_eq hunit a)

/-- The derivative of a formal curve `ψ : 𝒪_{Spec A, ρ} → k⟦X⟧` takes the differential of `a` to
the linear coefficient of the image of `a`. -/
theorem _root_.AlgHom.curveDerivative_kernelPointDifferential
    (ψ : (Spec (.of A)).presheaf.stalk ρ.kernelPoint →ₐ[k] k⟦X⟧) (a : A) :
    ψ.curveDerivative (ρ.kernelPointDifferential a) =
      coeff 1 (ψ (StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint a)) := by
  have hψ : ψ (StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint (a - algebraMap k A (ρ a))) =
      ψ (StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint a) - C (ρ a) := by
    rw [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self_apply]
  rw [ρ.kernelPointDifferential_eq_toCotangent a
    (g := ⟨_, (ρ.toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff _).mpr (by simp)⟩) rfl]
  exact (ψ.curveDerivative_toCotangent _).trans
    ((congrArg (coeff 1) hψ).trans (by simp))

/-- Every `k`-algebra homomorphism `φ : A → k⟦X⟧` with constant coefficient `ρ` is a formal curve
in `Spec A` through `ρ`: there is a derivative `v` of a formal curve with `v (d a) = coeff 1 (φ a)`
for all `a : A`. -/
theorem exists_mem_formalCurveDerivatives_kernelPoint {ρ : A →ₐ[k] k} (φ : A →ₐ[k] k⟦X⟧)
    (hφ : ∀ a, constantCoeff (φ a) = ρ a) :
    ∃ v ∈ formalCurveDerivatives k (Spec (.of A)) ρ.kernelPoint,
      ∀ a, v (ρ.kernelPointDifferential a) = coeff 1 (φ a) := by
  obtain ⟨ψ, rfl⟩ := exists_algHom_stalk_comp_eq ρ φ hφ
  exact ⟨ψ.curveDerivative, mem_formalCurveDerivatives_iff.mpr ⟨ψ, rfl⟩,
    ρ.curveDerivative_kernelPointDifferential ψ⟩

/-- **Formal curves in an affine scheme.** A tangent vector `v` of `Spec A` at the rational point
`ρ` is the derivative of a formal curve exactly when there is a `k`-algebra homomorphism
`φ : A → k⟦X⟧` with constant coefficient `ρ` such that `v` takes the differential at `ρ` of each
`a : A` to the linear coefficient of `φ a`. -/
theorem mem_formalCurveDerivatives_kernelPoint_iff {ρ : A →ₐ[k] k}
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of A)) ρ.kernelPoint)} :
    v ∈ formalCurveDerivatives k (Spec (.of A)) ρ.kernelPoint ↔
      ∃ φ : A →ₐ[k] k⟦X⟧, (∀ a, constantCoeff (φ a) = ρ a) ∧
        ∀ a, v (ρ.kernelPointDifferential a) = coeff 1 (φ a) := by
  constructor
  · rw [mem_formalCurveDerivatives_iff]
    rintro ⟨ψ, rfl⟩
    refine ⟨ψ.comp (StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint), fun a ↦ ?_,
      ρ.curveDerivative_kernelPointDifferential ψ⟩
    have h0 := ψ.constantCoeff_apply_eq_zero_of_mem_maximalIdeal
      ((ρ.toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff (a - algebraMap k A (ρ a))).mpr (by simp))
    rw [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes, map_sub, sub_eq_zero] at h0
    simpa using h0
  · rintro ⟨φ, hφ, hv⟩
    obtain ⟨w, hw, hwφ⟩ := exists_mem_formalCurveDerivatives_kernelPoint φ hφ
    rwa [ρ.dual_ext_kernelPointDifferential (Algebra.adjoin_univ k A)
      fun a _ ↦ (hv a).trans (hwφ a).symm]

/-- At a rational point `ρ` of the spectrum of a formally smooth `k`-algebra, for instance of an
affine space, the curve span is the whole tangent space. -/
theorem formalCurveSpan_kernelPoint_eq_top [Algebra.FormallySmooth k A] :
    formalCurveSpan k (Spec (.of A)) ρ.kernelPoint = ⊤ := by
  let x : Spec (.of A) := ρ.kernelPoint
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsLocalization x.asIdeal.primeCompl ((Spec (.of A)).presheaf.stalk x) :=
    StructureSheaf.isLocalization_atPrime_stalk_Spec (.of A) x
  have : IsScalarTower k A ((Spec (.of A)).presheaf.stalk x) :=
    StructureSheaf.isScalarTower_stalk_Spec k (.of A) x
  have : Algebra.FormallySmooth A ((Spec (.of A)).presheaf.stalk x) :=
    .of_isLocalization x.asIdeal.primeCompl
  have : Algebra.FormallySmooth k ((Spec (.of A)).presheaf.stalk x) := .comp k A _
  exact formalCurveSpan_eq_top ρ.algebraMap_residueField_kernelPoint_surjective

end TauCeti.AlgebraicGeometry
