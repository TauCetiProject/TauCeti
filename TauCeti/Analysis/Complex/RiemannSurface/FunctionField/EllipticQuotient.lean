/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Rescale
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Uniformization
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# The function field of the multiplicative elliptic quotient

The pullback from the quotient of the punctured complex plane by the powers of a contracting
unit `q` identifies its meromorphic functions with the fixed field of the shift `f(z) ↦ f(qz)`.
Invariance makes a function constant on each fibre of the projection. Holomorphy of the descended
map to the Riemann sphere follows from the local biholomorphism property of the projection.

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

/-- Pullbacks from the multiplicative elliptic quotient are invariant under rescaling by `q`. -/
@[simp]
theorem rescale_comapQuotientZPowers (f : MeromorphicFunction E) :
    rescale q (comapQuotientZPowers q f) = comapQuotientZPowers q f := by
  ext x
  rw [rescale_apply, comapQuotientZPowers_apply, comapQuotientZPowers_apply]
  congr 1
  simpa only [mul_comm q x] using QuotientGroup.mk_mul_of_mem x (Subgroup.mem_zpowers q)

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
    exact rescale_comapQuotientZPowers q g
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

end TauCeti.RiemannSurface.MeromorphicFunction
