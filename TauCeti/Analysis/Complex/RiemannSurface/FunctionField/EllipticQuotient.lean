/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Rescale
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Uniformization
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Data.Matrix.Transition

/-!
# The function field of the multiplicative elliptic quotient

The pullback from the quotient of the punctured complex plane by the powers of a contracting
unit `q` identifies its meromorphic functions with the fixed field of the shift `f(z) ↦ f(qz)`.
Invariance makes a function constant on each fibre of the projection. Holomorphy of the descended
map to the Riemann sphere follows from the local biholomorphism property of the projection.

Consequently an invertible matrix of meromorphic functions on the punctured plane descends to the
elliptic quotient exactly when it is fixed by the shift
(`mem_range_map_comapQuotientZPowers_iff`), and two fundamental solutions of the same
`q`-difference system `σ_q Y = A Y` differ by right multiplication by such a matrix
(`map_rescale_eq_mul_iff_existsUnique_fixed`, `map_rescale_eq_mul_iff_existsUnique_elliptic`).

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, §1.2.
-/

public noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface.MeromorphicFunction

variable (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)]

local notation "E" => ℂˣ ⧸ Subgroup.zpowers q
local notation "πq" => QuotientGroup.mk (s := Subgroup.zpowers q)

private theorem exists_ne_quotientZPowers :
    ∃ x y : ℂˣ, πq x ≠ πq y := by
  refine ⟨1, -1, fun h ↦ notMem_zpowers_of_norm_eq_one (u := (-1 : ℂˣ))
    (Fact.out : ‖(q : ℂ)‖ < 1).ne (by simp) ?_ (by simpa using QuotientGroup.eq.mp h)⟩
  intro he
  have he' := congrArg (fun x : ℂˣ ↦ (x : ℂ)) he
  norm_num at he'

/-- Pull a meromorphic function on the multiplicative elliptic quotient back to the punctured
plane along the quotient projection. -/
def comapQuotientZPowers : MeromorphicFunction E →ₐ[ℂ] MeromorphicFunction ℂˣ :=
  comap πq ((Subgroup.zpowers q).isLocalDiffeomorph_quotientMk (n := ω)
    |>.contMDiff.mdifferentiable (by simp)) (exists_ne_quotientZPowers q)

/-- The pullback is evaluated on the class of the given point. -/
@[simp]
theorem comapQuotientZPowers_apply (f : MeromorphicFunction E) (x : ℂˣ) :
    comapQuotientZPowers q f x = f (πq x) := by
  rw [comapQuotientZPowers, comap_apply]

private def descendQuotientZPowers (f : MeromorphicFunction ℂˣ) (hf : rescale q f = f) :
    MeromorphicFunction E := by
  let g : E → OnePoint ℂ := Quotient.lift f fun a b hab ↦ by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
      (QuotientGroup.eq.mp (Quotient.sound hab))
    have hb : b = q ^ n * a := by rw [hn, mul_comm, mul_inv_cancel_left]
    rw [hb, (rescale_eq_self_iff_forall_zpow q f).mp hf n a]
  have hg : g ∘ πq = f := Quotient.lift_comp_mk _ _
  refine ⟨g, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hp := (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := ω) x
    exact (hp.mdifferentiableAt_comp_iff (by simp)).mp (hg ▸ f.mdifferentiable x)
  · intro h
    exact f.coe_ne_infty (hg.symm.trans (congrArg (· ∘ πq) h))

private theorem descendQuotientZPowers_mk (f : MeromorphicFunction ℂˣ)
    (hf : rescale q f = f) (x : ℂˣ) :
    descendQuotientZPowers q f hf (πq x) = f x := by
  unfold descendQuotientZPowers
  exact (congrFun (coe_mk _ _ _) _).trans (Quotient.lift_mk _ _ _)

private theorem comapQuotientZPowers_descend (f : MeromorphicFunction ℂˣ)
    (hf : rescale q f = f) :
    comapQuotientZPowers q (descendQuotientZPowers q f hf) = f := by
  ext x
  rw [comapQuotientZPowers_apply, descendQuotientZPowers_mk]

/-- The pullbacks of meromorphic functions from the multiplicative elliptic quotient are exactly
the meromorphic functions fixed by the shift. -/
theorem fieldRange_comapQuotientZPowers :
    (comapQuotientZPowers q).fieldRange = IntermediateField.fixedField
      (Subgroup.zpowers (rescale q)) := by
  ext f
  rw [AlgHom.mem_fieldRange, IntermediateField.mem_fixedField_zpowers_iff]
  constructor
  · rintro ⟨g, rfl⟩
    ext x
    rw [rescale_apply, comapQuotientZPowers_apply, comapQuotientZPowers_apply]
    congr 1
    simpa only [mul_comm q x] using
      QuotientGroup.mk_mul_of_mem x (Subgroup.mem_zpowers q)
  · intro hf
    exact ⟨descendQuotientZPowers q f hf, comapQuotientZPowers_descend q f hf⟩

/-- The meromorphic function field on the multiplicative elliptic quotient is the fixed
field of rescaling on the punctured plane. -/
def quotientZPowersFixedFieldEquiv :
    MeromorphicFunction E ≃ₐ[ℂ]
      IntermediateField.fixedField (Subgroup.zpowers (rescale q)) :=
  (comapQuotientZPowers q).equivFieldRange.trans
    (IntermediateField.equivOfEq (fieldRange_comapQuotientZPowers q))

/-- The fixed-field equivalence is given by pullback. -/
@[simp]
theorem coe_quotientZPowersFixedFieldEquiv (f : MeromorphicFunction E) :
    (quotientZPowersFixedFieldEquiv q f : MeromorphicFunction ℂˣ) = comapQuotientZPowers q f := by
  rw [quotientZPowersFixedFieldEquiv, AlgEquiv.trans_apply]
  simp

/-- A descended meromorphic function takes its original value at any representative. -/
@[simp]
theorem quotientZPowersFixedFieldEquiv_symm_apply_mk
    (f : IntermediateField.fixedField (Subgroup.zpowers (rescale q))) (x : ℂˣ) :
    (quotientZPowersFixedFieldEquiv q).symm f (πq x) = (f : MeromorphicFunction ℂˣ) x := by
  have h := congrArg Subtype.val ((quotientZPowersFixedFieldEquiv q).apply_symm_apply f)
  rw [coe_quotientZPowersFixedFieldEquiv] at h
  rw [← comapQuotientZPowers_apply, h]

/-! ### Elliptic descent -/

local notation "𝓜" => MeromorphicFunction ℂˣ

section EllipticDescent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An invertible matrix over `𝓜` comes from the elliptic quotient
`ℂˣ ⧸ Subgroup.zpowers q` if and only if it is fixed by `rescale q`. -/
theorem mem_range_map_comapQuotientZPowers_iff (P : GL n (𝓜)) :
    P ∈ (Matrix.GeneralLinearGroup.map (n := n) (comapQuotientZPowers q).toRingHom).range ↔
      Matrix.GeneralLinearGroup.map (rescale q).toRingHom P = P := by
  rw [Matrix.GeneralLinearGroup.mem_range_map_iff]
  constructor
  · intro h
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨g, hg⟩ := h i j
    have hfix : rescale q ((P : Matrix n n (𝓜)) i j) = (P : Matrix n n (𝓜)) i j := by
      have hmem : (P : Matrix n n (𝓜)) i j ∈ (comapQuotientZPowers q).fieldRange :=
        AlgHom.mem_fieldRange.mpr ⟨g, hg⟩
      rwa [fieldRange_comapQuotientZPowers, IntermediateField.mem_fixedField_zpowers_iff] at hmem
    rw [Matrix.GeneralLinearGroup.map_apply]
    exact hfix
  · intro hP i j
    have hfix : rescale q ((P : Matrix n n (𝓜)) i j) = (P : Matrix n n (𝓜)) i j := by
      have h := congrArg (fun M : GL n (𝓜) ↦ (M : Matrix n n (𝓜)) i j) hP
      rwa [Matrix.GeneralLinearGroup.map_apply] at h
    have hmem : (P : Matrix n n (𝓜)) i j ∈ (comapQuotientZPowers q).fieldRange := by
      rw [fieldRange_comapQuotientZPowers, IntermediateField.mem_fixedField_zpowers_iff]
      exact hfix
    simpa [AlgHom.mem_fieldRange, RingHom.mem_range] using hmem

end EllipticDescent

/-! ### Fundamental-solution freedom -/

section Freedom

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fact (‖(q : ℂ)‖ < 1)] in
/-- The ratio `Y⁻¹ * Y'` of two solutions of the same system is fixed by `rescale q`. -/
theorem map_rescale_inv_mul_of_eq_mul {A Y Y' : GL n (𝓜)}
    (hY : Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y = A * Y)
    (hY' : Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y' = A * Y') :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (Y⁻¹ * Y') = Y⁻¹ * Y' := by
  let σ := (rescale q).toRingHom
  have h (Z : GL n 𝓜) (hZ : Matrix.GeneralLinearGroup.map σ Z = A * Z) :
      ((A⁻¹ : GL n 𝓜) : Matrix n n 𝓜) * (Z : Matrix n n 𝓜).map σ = Z := by
    rw [← Matrix.GeneralLinearGroup.val_map_apply, ← Units.val_mul, hZ, inv_mul_cancel_left]
  apply Units.ext
  simpa only [Matrix.GeneralLinearGroup.val_map_apply, Units.val_mul] using
    σ.map_matrix_inv_mul_eq_self_of_mul_map_eq (h Y hY) (h Y' hY')

omit [Fact (‖(q : ℂ)‖ < 1)] in
/-- Two fundamental solutions of the same `q`-difference system `σ_q Y = A Y` differ by right
multiplication by a unique `rescale q`-invariant invertible matrix. -/
theorem map_rescale_eq_mul_iff_existsUnique_fixed {A Y Y' : GL n (𝓜)}
    (hY : Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y = A * Y) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y' = A * Y' ↔
      ∃! P : GL n (𝓜), Matrix.GeneralLinearGroup.map (rescale q).toRingHom P = P ∧ Y' = Y * P := by
  constructor
  · intro hY'
    have hmul : Y' = Y * (Y⁻¹ * Y') := by simp
    exact ⟨Y⁻¹ * Y', ⟨map_rescale_inv_mul_of_eq_mul q hY hY', hmul⟩,
      fun P hP ↦ mul_left_cancel (hP.2.symm.trans hmul)⟩
  · rintro ⟨P, ⟨hP, rfl⟩, _⟩
    rw [map_mul, hY, hP, mul_assoc]

/-- Two fundamental solutions of `σ_q Y = A Y` differ by right multiplication by a unique
invertible matrix of meromorphic functions on the elliptic quotient `ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem map_rescale_eq_mul_iff_existsUnique_elliptic {A Y Y' : GL n (𝓜)}
    (hY : Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y = A * Y) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y' = A * Y' ↔
      ∃! P : GL n (MeromorphicFunction E),
        Y' = Y * Matrix.GeneralLinearGroup.map (comapQuotientZPowers q).toRingHom P := by
  rw [map_rescale_eq_mul_iff_existsUnique_fixed q hY]
  constructor
  · rintro ⟨P, ⟨hP, hYP⟩, _⟩
    obtain ⟨Q, rfl⟩ := (mem_range_map_comapQuotientZPowers_iff q P).2 hP
    exact ⟨Q, hYP, fun Q' hQ' ↦
      Matrix.GeneralLinearGroup.map_injective (comapQuotientZPowers q).injective
        (mul_left_cancel (hQ'.symm.trans hYP))⟩
  · rintro ⟨Q, hQ, _⟩
    refine ⟨Matrix.GeneralLinearGroup.map (comapQuotientZPowers q).toRingHom Q, ⟨?_, hQ⟩,
      fun P hP ↦ mul_left_cancel (hP.2.symm.trans hQ)⟩
    exact (mem_range_map_comapQuotientZPowers_iff q _).1 ⟨Q, rfl⟩

end Freedom

end TauCeti.RiemannSurface.MeromorphicFunction
