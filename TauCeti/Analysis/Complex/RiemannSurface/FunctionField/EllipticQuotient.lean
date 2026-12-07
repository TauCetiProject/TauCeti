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

private theorem exists_ne_quotientZpowers :
    ∃ x y : ℂˣ, πq x ≠ πq y := by
  refine ⟨1, -1, fun h ↦ notMem_zpowers_of_norm_eq_one (u := (-1 : ℂˣ))
    (Fact.out : ‖(q : ℂ)‖ < 1).ne (by simp) ?_ (by simpa using QuotientGroup.eq.mp h)⟩
  intro he
  have he' := congrArg (fun x : ℂˣ ↦ (x : ℂ)) he
  norm_num at he'

/-- Pull a meromorphic function on the multiplicative elliptic quotient back to the punctured
plane along the quotient projection. -/
def comapQuotientZpowers : MeromorphicFunction E →ₐ[ℂ] MeromorphicFunction ℂˣ :=
  comap πq ((Subgroup.zpowers q).isLocalDiffeomorph_quotientMk (n := ω)
    |>.contMDiff.mdifferentiable (by simp)) (exists_ne_quotientZpowers q)

/-- The pullback is evaluated on the class of the given point. -/
@[simp]
theorem comapQuotientZpowers_apply (f : MeromorphicFunction E) (x : ℂˣ) :
    comapQuotientZpowers q f x = f (πq x) := by
  rw [comapQuotientZpowers, comap_apply]

private def descendQuotientZpowers (f : MeromorphicFunction ℂˣ) (hf : rescale q f = f) :
    MeromorphicFunction E := by
  let g : E → OnePoint ℂ := Quotient.lift f fun a b hab ↦ by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
      (QuotientGroup.eq.mp (Quotient.sound hab))
    have hb : b = q ^ n * a := by rw [hn, mul_comm, mul_inv_cancel_left]
    rw [hb, (rescale_eq_self_iff_forall_zpow q f).mp hf n a]
  have hg : g ∘ πq = f := funext fun _ ↦ rfl
  refine ⟨g, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hp := (Subgroup.zpowers q).isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := ω) x
    exact (hp.mdifferentiableAt_comp_iff (by simp)).mp (hg ▸ f.mdifferentiable x)
  · intro h
    exact f.coe_ne_infty (hg.symm.trans (congrArg (· ∘ πq) h))

private theorem comapQuotientZpowers_descend (f : MeromorphicFunction ℂˣ)
    (hf : rescale q f = f) :
    comapQuotientZpowers q (descendQuotientZpowers q f hf) = f := by
  ext x
  rw [comapQuotientZpowers_apply]
  unfold descendQuotientZpowers
  rfl

/-- The pullbacks of meromorphic functions from the multiplicative elliptic quotient are exactly
the meromorphic functions fixed by the shift. -/
theorem fieldRange_comapQuotientZpowers :
    (comapQuotientZpowers q).fieldRange = IntermediateField.fixedField
      (Subgroup.zpowers (rescale q)) := by
  ext f
  rw [AlgHom.mem_fieldRange, IntermediateField.mem_fixedField_zpowers_iff]
  constructor
  · rintro ⟨g, rfl⟩
    ext x
    rw [rescale_apply, comapQuotientZpowers_apply, comapQuotientZpowers_apply]
    congr 1
    simpa only [mul_comm q x] using
      QuotientGroup.mk_mul_of_mem x (Subgroup.mem_zpowers q)
  · intro hf
    exact ⟨descendQuotientZpowers q f hf, comapQuotientZpowers_descend q f hf⟩

/-- The meromorphic function field on the multiplicative elliptic quotient is the fixed
field of rescaling on the punctured plane. -/
def quotientZpowersFixedFieldEquiv :
    MeromorphicFunction E ≃ₐ[ℂ]
      IntermediateField.fixedField (Subgroup.zpowers (rescale q)) :=
  (comapQuotientZpowers q).equivFieldRange.trans
    (IntermediateField.equivOfEq (fieldRange_comapQuotientZpowers q))

/-- The fixed-field equivalence is given by pullback. -/
@[simp]
theorem coe_quotientZpowersFixedFieldEquiv (f : MeromorphicFunction E) :
    (quotientZpowersFixedFieldEquiv q f : MeromorphicFunction ℂˣ) = comapQuotientZpowers q f := by
  rw [quotientZpowersFixedFieldEquiv, AlgEquiv.trans_apply]
  simp

/-- A descended meromorphic function takes its original value at any representative. -/
@[simp]
theorem quotientZpowersFixedFieldEquiv_symm_apply_mk
    (f : IntermediateField.fixedField (Subgroup.zpowers (rescale q))) (x : ℂˣ) :
    (quotientZpowersFixedFieldEquiv q).symm f (πq x) = (f : MeromorphicFunction ℂˣ) x := by
  have h := congrArg Subtype.val ((quotientZpowersFixedFieldEquiv q).apply_symm_apply f)
  rw [coe_quotientZpowersFixedFieldEquiv] at h
  rw [← comapQuotientZpowers_apply, h]

end TauCeti.RiemannSurface.MeromorphicFunction
