/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightPattern
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Coalgebra.Subcoalgebra.RegularSubcomodule

/-!
# The positive real part of a semisimple complex point

Let `G` be an affine group over `ℂ` with coordinate Hopf algebra `H`, and let `s ∈ G(ℂ)` be a
semisimple point. Its *positive real part* is the point `r ∈ G(ℂ)` that acts on every eigenspace
of `s`, in every finite-dimensional representation, by the absolute value of the eigenvalue
(`TauCeti.HopfAlgebra.IsPositiveRealPart`). For `G = GLₙ` and `s` diagonal with entries `zᵢ` it is
the diagonal matrix with entries `|zᵢ|`.

Such a point exists and is unique (`TauCeti.HopfAlgebra.existsUnique_positiveRealPart`).

* It exists because the Zariski closure of the powers of `s` is the diagonalizable group `D(Λ)` on
  the group `Λ ⊆ ℂˣ` of eigenvalues of `s`, and the weight spaces of `D(Λ)` are the eigenspaces of
  `s`. The character `z ↦ |z|` of `Λ` is a point of `D(Λ)`, and its image in `G` is `r`. It plays
  the role of the positive real factor `q ^ ℜ(s)` of Ciubotaru and Harris in the polar
  decomposition of a torus containing `s`.
* It is unique because the eigenspaces of the semisimple point `s` span every finite-dimensional
  representation, so the action of `r` on each of them is prescribed, and a point is determined
  by its actions on the finite-dimensional representations.

The trace of `r` in a representation is the value at `q` of the weight pattern of `s`: if `s` is
`q`-geometric for some `0 < q ≠ 1`, then `tr(r) = ∑ᵢ nᵢ (√q) ^ i`, where `nᵢ` counts the
eigenvalues of `s` of absolute value `(√q) ^ i`
(`TauCeti.HopfAlgebra.IsPositiveRealPart.trace_basePointsRepresentation`). This is how weight
patterns determine the characters of positive real parts.

No reductivity or finiteness of `G` is used.

## Main definitions

* `TauCeti.HopfAlgebra.IsPositiveRealPart s r`: on every finite-dimensional comodule, `r` acts on
  the `μ`-eigenspace of `s` by `|μ|`.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.positiveRealPart`: the positive real part of a semisimple
  point.

## Main results

* `TauCeti.HopfAlgebra.IsSemisimplePoint.basePointsRepresentation_positiveRealPart`: the positive
  real part acts by `|μ|` on the `μ`-eigenspace of `s` in every comodule.
* `TauCeti.HopfAlgebra.IsPositiveRealPart.unique`: a semisimple point has at most one positive real
  part.
* `TauCeti.HopfAlgebra.existsUnique_positiveRealPart`: a semisimple point has exactly one positive
  real part.
* `TauCeti.HopfAlgebra.isPositiveRealPart_mul_mul_inv_iff`: conjugating `s` conjugates its positive
  real parts.
* `TauCeti.HopfAlgebra.IsPositiveRealPart.trace_basePointsRepresentation`: the trace of the
  positive real part of a `q`-geometric semisimple point from its weight pattern.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §6 (the polar decomposition `T(ℂ) = T_ℝ · T_c`) and §10.1,
  Proposition 10.2.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§4 and 8.
-/

public section

open Module WithConv

namespace TauCeti

namespace HopfAlgebra

universe v w

section Semiring

variable {H : Type v} [Semiring H] [_root_.HopfAlgebra ℂ H] {s r r' : WithConv (H →ₐ[ℂ] ℂ)}

/-- A point `r` of the complex affine group with coordinate Hopf algebra `H` is a *positive real
part* of the point `s` if on every finite-dimensional comodule `r` acts on the eigenspace of `s` at
`μ` by the scalar `|μ|`, for every `μ ∈ ℂ`.

For a semisimple point `s` exactly one such `r` exists
(`TauCeti.HopfAlgebra.existsUnique_positiveRealPart`); it is the positive real factor of `s` in the
polar decomposition of a maximal torus containing `s`. For a point that is not semisimple the
condition does not determine `r`: a unipotent point `u ≠ 1` of `SL₂` has the single eigenvalue
`1`, and both `u` and `1` act as the identity on its fixed vectors. The comodules range over the
universe of `ℂ`; by `TauCeti.HopfAlgebra.IsPositiveRealPart.basePointsRepresentation_apply` this
covers all comodules, in every universe. -/
def IsPositiveRealPart (s r : WithConv (H →ₐ[ℂ] ℂ)) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M] (μ : ℂ),
    ∀ v ∈ (Comodule.basePointsRepresentation (H := H) M s).eigenspace μ,
      Comodule.basePointsRepresentation (H := H) M r v = (‖μ‖ : ℂ) • v

/-- The definition of a positive real part, restated. -/
theorem isPositiveRealPart_def :
    IsPositiveRealPart s r ↔
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M] (μ : ℂ),
        ∀ v ∈ (Comodule.basePointsRepresentation (H := H) M s).eigenspace μ,
          Comodule.basePointsRepresentation (H := H) M r v = (‖μ‖ : ℂ) • v :=
  Iff.rfl

/-- A comodule morphism `f` that is injective transports the eigenvectors of `s` to its source:
if `f x` is an eigenvector of `s` at `μ`, then so is `x`. -/
private theorem mem_eigenspace_of_hom {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [Comodule ℂ H M] [AddCommGroup N] [Module ℂ N] [Comodule ℂ H N] (f : Comodule.Hom ℂ H N M)
    (hf : Function.Injective f) {μ : ℂ} {x : N}
    (hx : f x ∈ (Comodule.basePointsRepresentation (H := H) M s).eigenspace μ) :
    x ∈ (Comodule.basePointsRepresentation (H := H) N s).eigenspace μ := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  exact hf (by rw [Comodule.Hom.map_basePointsRepresentation, hx, map_smul])

/-- The positive-real-part condition on a finite-dimensional comodule in any universe. -/
private theorem IsPositiveRealPart.basePointsRepresentation_apply_of_finite
    (hr : IsPositiveRealPart s r) (M : Type w) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M]
    [Module.Finite ℂ M] {μ : ℂ} {v : M}
    (hv : v ∈ (Comodule.basePointsRepresentation (H := H) M s).eigenspace μ) :
    Comodule.basePointsRepresentation (H := H) M r v = (‖μ‖ : ℂ) • v := by
  -- A finite-dimensional comodule has an isomorphic copy in the universe of `ℂ`.
  have : Small.{0} M := Module.Finite.small ℂ M
  let f := Comodule.ofShrink.{0, v, w, 0} ℂ H M
  have hf : Function.Injective f := by
    rw [show ⇑f = Shrink.linearEquiv.{0} ℂ M from funext (Comodule.ofShrink_apply ℂ H M)]
    exact (Shrink.linearEquiv.{0} ℂ M).injective
  obtain ⟨x, rfl⟩ : ∃ x, f x = v := ⟨(Shrink.linearEquiv.{0} ℂ M).symm v,
    (Comodule.ofShrink_apply ℂ H M _).trans (LinearEquiv.apply_symm_apply _ v)⟩
  rw [← Comodule.Hom.map_basePointsRepresentation,
    hr (Shrink.{0} M) μ x (mem_eigenspace_of_hom f hf hv), map_smul]

/-- A positive real part of `s` acts on the eigenspace of `s` at `μ` by `|μ|`, on every comodule,
finite-dimensional or not, in any universe. -/
theorem IsPositiveRealPart.basePointsRepresentation_apply (hr : IsPositiveRealPart s r)
    (M : Type w) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] {μ : ℂ} {v : M}
    (hv : v ∈ (Comodule.basePointsRepresentation (H := H) M s).eigenspace μ) :
    Comodule.basePointsRepresentation (H := H) M r v = (‖μ‖ : ℂ) • v := by
  -- Over a field `H` is flat, and `v` lies in a finite-dimensional subcomodule `N`.
  have : Module.Projective ℂ H :=
    let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
    inferInstance
  obtain ⟨N, hN, hvN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := H) v
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup ℂ
  have : Module.Finite ℂ N := hN
  let f := Subcomodule.subtype N
  obtain ⟨x, rfl⟩ : ∃ x, f x = v := ⟨⟨v, hvN⟩, Subcomodule.subtype_apply N _⟩
  rw [← Comodule.Hom.map_basePointsRepresentation,
    hr.basePointsRepresentation_apply_of_finite N
      (mem_eigenspace_of_hom f (Subcomodule.subtype_injective N) hv), map_smul]

/-- Two positive real parts of a semisimple point act equally on every finite-dimensional
comodule: the eigenspaces of the semisimple point span it. -/
private theorem IsPositiveRealPart.basePointsRepresentation_eq_of_finite (hs : IsSemisimplePoint s)
    (hr : IsPositiveRealPart s r) (hr' : IsPositiveRealPart s r') (M : Type w) [AddCommGroup M]
    [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M] :
    Comodule.basePointsRepresentation (H := H) M r =
      Comodule.basePointsRepresentation (H := H) M r' := by
  have hle : ⨆ μ, (Comodule.basePointsRepresentation (H := H) M s).eigenspace μ ≤
      LinearMap.ker (Comodule.basePointsRepresentation (H := H) M r -
        Comodule.basePointsRepresentation (H := H) M r') :=
    iSup_le fun μ v hv ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hr.basePointsRepresentation_apply M hv,
        hr'.basePointsRepresentation_apply M hv, sub_self]
  rwa [Module.End.IsSemisimple.iSup_eigenspace_eq_top hs.isSemisimple_basePointsRepresentation,
    top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hle

/-- **A semisimple point has at most one positive real part.** The eigenspaces of `s` span every
finite-dimensional comodule, so they prescribe the action of a positive real part on it, and the
finite-dimensional comodules separate points. -/
theorem IsPositiveRealPart.unique (hs : IsSemisimplePoint s) (hr : IsPositiveRealPart s r)
    (hr' : IsPositiveRealPart s r') : r = r' := by
  -- Over a field, `H` is a free module.
  have : Module.Free ℂ H :=
    let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
    Module.Free.of_divisionRing ℂ H
  apply ofConv_injective
  -- The regular comodules of the finite-dimensional subcoalgebras separate points.
  refine Comodule.eq_of_forall_finiteSubcoalgebra_endOfPoint_eq _ _ fun D hD ↦ ?_
  let _ : AddCommGroup D.toRegularSubcomodule := Module.addCommMonoidToAddCommGroup ℂ
  have : Module.Finite ℂ D.toRegularSubcomodule := by
    rwa [← Subcoalgebra.toRegularSubcomodule_toSubmodule] at hD
  have h := hr.basePointsRepresentation_eq_of_finite hs hr' D.toRegularSubcomodule
  rw [Comodule.basePointsRepresentation_eq_conj_endOfPoint,
    Comodule.basePointsRepresentation_eq_conj_endOfPoint] at h
  exact (TensorProduct.lid ℂ D.toRegularSubcomodule).conj.injective h

/-- **Conjugation and positive real parts.** If `r` is a positive real part of `s`, then
`g r g⁻¹` is a positive real part of `g s g⁻¹`. -/
theorem IsPositiveRealPart.mul_mul_inv (hr : IsPositiveRealPart s r)
    (g : WithConv (H →ₐ[ℂ] ℂ)) : IsPositiveRealPart (g * s * g⁻¹) (g * r * g⁻¹) := by
  intro M _ _ _ _ μ v hv
  set ρ := Comodule.basePointsRepresentation (R := ℂ) (H := H) M
  have hg (w : M) : ρ g (ρ g⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  -- The vector `g⁻¹ v` lies in the eigenspace of `s` at `μ`.
  have hv' : ρ g⁻¹ v ∈ (ρ s).eigenspace μ := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have h := congrArg (ρ g⁻¹) hv
    rwa [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp
      (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_smul] at h
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hr.basePointsRepresentation_apply M hv', map_smul, hg]

/-- **Conjugating a point conjugates its positive real parts.** -/
@[simp]
theorem isPositiveRealPart_mul_mul_inv_iff {g : WithConv (H →ₐ[ℂ] ℂ)} :
    IsPositiveRealPart (g * s * g⁻¹) (g * r * g⁻¹) ↔ IsPositiveRealPart s r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_mul_inv g⟩
  simpa [mul_assoc] using h.mul_mul_inv g⁻¹

/-- The identity point is its own positive real part. -/
@[simp]
theorem isPositiveRealPart_one : IsPositiveRealPart (1 : WithConv (H →ₐ[ℂ] ℂ)) 1 := by
  intro M _ _ _ _ μ v hv
  rw [map_one, Module.End.mem_eigenspace_iff, one_apply_eq_self] at hv
  rw [map_one, one_apply_eq_self]
  by_cases hv0 : v = 0
  · rw [hv0, smul_zero]
  -- A nonzero fixed vector forces `μ = 1`.
  obtain rfl : μ = 1 := smul_left_injective ℂ hv0 (by simpa only [one_smul] using hv.symm)
  rw [norm_one, Complex.ofReal_one, one_smul]

/-- **The trace of the positive real part from the weight pattern.** Let `0 < q ≠ 1`, and let `s`
be a semisimple `q`-geometric point with positive real part `r`. On a finite-dimensional
comodule `M`, the trace of `r` is `∑ᵢ nᵢ (√q) ^ i`, where `nᵢ` is the weight pattern of `s` on
`M`: the number of eigenvalues of `s` of absolute value `(√q) ^ i`, counted with multiplicity. So
points with equal weight patterns have positive real parts with equal characters. -/
theorem IsPositiveRealPart.trace_basePointsRepresentation {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1)
    (hs : IsSemisimplePoint s) (hg : IsGeometricPoint q s) (hr : IsPositiveRealPart s r)
    (M : Type w) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M] :
    LinearMap.trace ℂ M (Comodule.basePointsRepresentation (H := H) M r) =
      ∑ᶠ i : ℤ, (End.weightPattern (Comodule.basePointsRepresentation (H := H) M s) q i : ℂ) *
        ((√q ^ i : ℝ) : ℂ) := by
  refine Module.End.trace_eq_finsum_weightPattern_mul hq₀ hq₁ ?_ _ fun i v hv ↦ ?_
  · -- The eigenvalues of `s` on `M` have norms in `(√q) ^ ℤ` and their eigenspaces span `M`.
    refine Module.End.iSup_normEigenspace_zpow_eq_top_iff.2
      ⟨Module.End.IsSemisimple.iSup_eigenspace_eq_top hs.isSemisimple_basePointsRepresentation,
        fun μ hμ ↦ hg.exists_norm_eq M ?_⟩
    rwa [Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation]
  · -- On the eigenspaces at the eigenvalues of norm `(√q) ^ i`, `r` acts by `(√q) ^ i`.
    have hle : (Comodule.basePointsRepresentation (H := H) M s).normEigenspace (√q ^ i) ≤
        LinearMap.ker (Comodule.basePointsRepresentation (H := H) M r -
          ((√q ^ i : ℝ) : ℂ) • LinearMap.id) :=
      Module.End.normEigenspace_le_iff.2 fun μ hμ w hw ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, hr.basePointsRepresentation_apply M hw, hμ,
          LinearMap.smul_apply, LinearMap.id_apply, sub_self]
    have hv' := hle hv
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv'

end Semiring

section Existence

variable {H : Type} [CommRing H] [_root_.HopfAlgebra ℂ H] {s : WithConv (H →ₐ[ℂ] ℂ)}

/-- The character `z ↦ |z|` of the eigenvalue group of a point. -/
private noncomputable def absChar (s : WithConv (H →ₐ[ℂ] ℂ)) : eigenvalueSubgroup s →* ℂ :=
  (Complex.ofRealHom : ℝ →* ℂ).comp
    ((normHom : ℂ →*₀ ℝ).toMonoidHom.comp ((Units.coeHom ℂ).comp (eigenvalueSubgroup s).subtype))

/-- The character `z ↦ |z|` sends `z` to `|z|`. -/
private theorem absChar_apply (z : eigenvalueSubgroup s) : absChar s z = ‖((z : ℂˣ) : ℂ)‖ :=
  (rfl)

/-- The **positive real part** of a semisimple point `s`: the image of the point `z ↦ |z|` of the
diagonalizable group `D(Λ)` on the eigenvalue group `Λ` of `s`, the Zariski closure of the powers
of `s`. It is the unique positive real part of `s`
(`TauCeti.HopfAlgebra.existsUnique_positiveRealPart`). -/
noncomputable def IsSemisimplePoint.positiveRealPart (hs : IsSemisimplePoint s) :
    WithConv (H →ₐ[ℂ] ℂ) :=
  BialgHom.mapDomain hs.diagonalizableHom
    (toConv (MonoidAlgebra.lift ℂ ℂ (eigenvalueSubgroup s) (absChar s)))

/-- **The positive real part acts on each eigenspace by the absolute value of the eigenvalue**, in
every comodule, finite-dimensional or not. -/
theorem IsSemisimplePoint.basePointsRepresentation_positiveRealPart (hs : IsSemisimplePoint s)
    (M : Type w) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] {μ : ℂ} {v : M}
    (hv : v ∈ (Comodule.basePointsRepresentation (H := H) M s).eigenspace μ) :
    Comodule.basePointsRepresentation (H := H) M hs.positiveRealPart v = (‖μ‖ : ℂ) • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  -- The eigenvalue `μ` is a character of the closure of the powers of `s`, whose weight space is
  -- the eigenspace of `s` at `μ`.
  obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩)
  rw [← hs.weightSpace_diagonalizableHom M z] at hv
  rw [IsSemisimplePoint.positiveRealPart,
    DiagonalizableGroup.basePointsRepresentation_mapDomain_of_mem_weightSpace _ _ hv,
    Units.smul_def, DiagonalizableGroup.charOfPoint_apply_coe, ofConv_toConv,
    MonoidAlgebra.lift_single, one_smul, absChar_apply]

/-- The positive real part of a semisimple point is a positive real part of it. -/
theorem IsSemisimplePoint.isPositiveRealPart_positiveRealPart (hs : IsSemisimplePoint s) :
    IsPositiveRealPart s hs.positiveRealPart :=
  fun M _ _ _ _ _ _ hv ↦ hs.basePointsRepresentation_positiveRealPart M hv

/-- The positive real parts of a semisimple point are exactly its positive real part. -/
theorem IsSemisimplePoint.isPositiveRealPart_iff (hs : IsSemisimplePoint s)
    {r : WithConv (H →ₐ[ℂ] ℂ)} : IsPositiveRealPart s r ↔ r = hs.positiveRealPart :=
  ⟨fun hr ↦ hr.unique hs hs.isPositiveRealPart_positiveRealPart,
    fun h ↦ h ▸ hs.isPositiveRealPart_positiveRealPart⟩

/-- **Existence and uniqueness of the positive real part.** A semisimple point `s` of a complex
affine group has exactly one point `r` acting on every eigenspace of `s`, in every
finite-dimensional representation, by the absolute value of the eigenvalue. -/
theorem existsUnique_positiveRealPart (hs : IsSemisimplePoint s) :
    ∃! r : WithConv (H →ₐ[ℂ] ℂ), IsPositiveRealPart s r :=
  ⟨hs.positiveRealPart, hs.isPositiveRealPart_positiveRealPart, fun _ hr ↦ hr.unique hs
    hs.isPositiveRealPart_positiveRealPart⟩

end Existence

end HopfAlgebra

end TauCeti
