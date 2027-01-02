/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TwistedCharacter
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Twisted characters are twisted class functions

Let `M` be a representation of an affine group `G = Spec H` over `k`, let `F` be a linear
endomorphism of `M`, and let `σ` be an endomorphism of `G`. If `F g = σ(g) F` on `M` for all points
`g`, then the twisted character of `F`, the trace of `u F` for the universal point `u`, is a twisted
class function for `σ`. If `H ⊗ M` is free over `H`, then this is the function `g ↦ tr(g F | M)`. If
`M` is free of finite rank over `k`, then all coefficients of the characteristic polynomial of `u F`
are twisted class functions.

## Main results

* `TauCeti.Comodule.twistedCharacter_mem_twistedClassFunctions`: twisted characters are twisted
  class functions.
* `TauCeti.Comodule.coeff_twistedCharpoly_mem_twistedClassFunctions`: so are the coefficients of the
  twisted characteristic polynomial.
* `TauCeti.Comodule.endOfPoint_mul_mul_mapDomain_inv_comp_baseChange`: twisted conjugation of `g`
  by points is conjugation of `g F` by automorphisms.
* `TauCeti.Comodule.endOfPoint_comp_baseChange_pow`: the powers of `g F` are given by twisted norms.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open Module TensorProduct WithConv

namespace TauCeti.Comodule

variable {k H M : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M] {σ : H →ₐc[k] H} {F : End k M}

section Points

variable {A : Type*} [CommSemiring A] [Algebra k A]
  (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
    corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F)

include hF

/-- On points, a morphism `F` from `M` to its twist by `σ` satisfies `F g = σ(g) F`. -/
theorem baseChange_comp_endOfPoint_eq_mapDomain (g : WithConv (H →ₐ[k] A)) :
    F.baseChange A ∘ₗ endOfPoint M g.ofConv =
      endOfPoint M (σ.mapDomain g).ofConv ∘ₗ F.baseChange A := by
  rw [BialgHom.mapDomain_apply, ofConv_toConv]
  refine baseChange_comp_endOfPoint_of_coact F (σ : H →ₐ[k] H) (fun m ↦ ?_) g.ofConv
  rw [corestrictCoact_eq_lTensor] at hF
  exact LinearMap.congr_fun hF m

/-- If `F g = σ(g) F` on `M` for all points `g`, then `g x σ(g)⁻¹ F` is the conjugate of `x F` by
`g`. -/
theorem endOfPoint_mul_mul_mapDomain_inv_comp_baseChange (g x : WithConv (H →ₐ[k] A)) :
    endOfPoint M (g * x * (σ.mapDomain g)⁻¹).ofConv ∘ₗ F.baseChange A =
      (pointsAction M g).conj (endOfPoint M x.ofConv ∘ₗ F.baseChange A) := by
  have h : endOfPoint M (g * x * (σ.mapDomain g)⁻¹).ofConv ∘ₗ
      endOfPoint M (σ.mapDomain g).ofConv = endOfPoint M (g * x).ofConv := by
    rw [← endOfPoint_convMul, inv_mul_cancel_right]
  rw [LinearEquiv.conj_apply, LinearEquiv.eq_comp_toLinearMap_symm, pointsAction_toLinearMap,
    LinearMap.comp_assoc, baseChange_comp_endOfPoint_eq_mapDomain hF, ← LinearMap.comp_assoc, h,
    endOfPoint_convMul, LinearMap.comp_assoc]

/-- If `F g = σ(g) F` on `M` for all points `g`, then `(g F) ^ n` is the action of the twisted norm
`g σ(g) ⋯ σ ^ (n - 1)(g)` composed with `F ^ n`. -/
theorem endOfPoint_comp_baseChange_pow (g : WithConv (H →ₐ[k] A)) (n : ℕ) :
    (endOfPoint M g.ofConv ∘ₗ F.baseChange A) ^ n =
      endOfPoint M (σ.mapDomain.twistedNorm n g).ofConv ∘ₗ (F ^ n).baseChange A := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', ih, MonoidHom.twistedNorm_succ, endOfPoint_convMul, pow_succ',
      Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.baseChange_comp,
      LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (F.baseChange A),
      baseChange_comp_endOfPoint_eq_mapDomain hF, LinearMap.comp_assoc]

end Points

/-- **Twisted characters are twisted class functions.** Let `F` be a morphism from `M` to its twist
by `σ`, that is `F g = σ(g) F` for all points `g`. Then the twisted character of `F` is a twisted
class function for `σ`. If `H ⊗ M` is not free over `H`, then it is zero. -/
theorem twistedCharacter_mem_twistedClassFunctions
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F) :
    twistedCharacter k H M F ∈ σ.twistedClassFunctions := by
  by_cases hfree : Module.Free H (H ⊗[k] M)
  swap
  · rw [twistedCharacter_eq_zero_of_not_free hfree]
    exact zero_mem _
  rw [BialgHom.mem_twistedClassFunctions_iff_forall]
  intro A _ _ g x
  rw [AlgHom.apply_twistedCharacter, AlgHom.apply_twistedCharacter,
    endOfPoint_mul_mul_mapDomain_inv_comp_baseChange hF, LinearMap.trace_linearEquiv_conj]

/-- **The coefficients of the twisted characteristic polynomial are twisted class functions**, if
`F` is a morphism from `M` to its twist by `σ`. -/
theorem coeff_twistedCharpoly_mem_twistedClassFunctions {k H M : Type*} [CommSemiring k]
    [CommRing H] [HopfAlgebra k H] [AddCommMonoid M] [Module k M] [Comodule k H M]
    [Module.Free k M] [Module.Finite k M] {σ : H →ₐc[k] H} {F : End k M}
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F) (n : ℕ) :
    (twistedCharpoly k H M F).coeff n ∈ σ.twistedClassFunctions := by
  rw [BialgHom.mem_twistedClassFunctions_iff_forall_commRing]
  intro A _ _ g x
  rw [AlgHom.apply_coeff_twistedCharpoly, AlgHom.apply_coeff_twistedCharpoly,
    endOfPoint_mul_mul_mapDomain_inv_comp_baseChange hF, LinearEquiv.charpoly_conj]

end TauCeti.Comodule
