/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Unitary uniqueness of the cyclic GNS representation

A cyclic vector representation of a positive functional is unitarily equivalent to its
canonical GNS representation. `PositiveLinearMap.gnsEquiv` sends the class of `a` to
`π a ξ`, intertwines the representations, and is uniquely characterized by this class-map
formula. This construction also applies to nonunital C⋆-algebras, provided the orbit of the
given vector is dense. Neither faithfulness nor normalization of the functional is required.

For a unital representation, `PositiveLinearMap.existsUnique_gnsEquiv` gives the usual
uniqueness statement in terms of the cyclic vector and the intertwining identity. Thus
concrete cyclic models can be identified with GNS without choosing bases or representatives
of null classes. Zero functionals and zero Hilbert spaces are included.

## References

* G. J. Murphy, *C⋆-Algebras and Operator Theory*, §3.3.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace PositiveLinearMap

variable {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A multiplicative star-preserving realization of a positive functional gives orbit vectors the
same norms as the corresponding GNS classes; neither linearity of `π` nor density of the orbit is
required. -/
theorem norm_apply_eq_norm_toGNS {F : Type*} [FunLike F A (H →L[ℂ] H)]
    [MulHomClass F A (H →L[ℂ] H)] [StarHomClass F A (H →L[ℂ] H)]
    (f : A →ₚ[ℂ] ℂ) (π : F) (ξ : H) (hf : ∀ a, inner ℂ ξ (π a ξ) = f a) (a : A) :
    ‖π a ξ‖ = ‖f.toGNS a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [TauCeti.norm_sq_apply_eq_re_inner_star_mul, RCLike.re_to_complex, hf, ← f.norm_toGNS_sq,
    ← Complex.ofReal_pow, Complex.ofReal_re]

variable (f : A →ₚ[ℂ] ℂ) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (hcyc : DenseRange (fun a : A => π a ξ))
  (hf : ∀ a, inner ℂ ξ (π a ξ) = f a)

/-- The unitary from the canonical GNS space to a cyclic vector realization of the same
positive functional. It sends the class of `a` to `π a ξ`. -/
noncomputable def gnsEquiv : f.GNS ≃ₗᵢ[ℂ] H :=
  (LinearEquiv.refl ℂ A).extendOfIsometry f.toGNS.toLinearMap
    ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp (LinearMap.ofClass π))
    f.denseRange_toGNS hcyc (f.norm_apply_eq_norm_toGNS π ξ hf)

/-- The GNS unitary takes an algebra class to the corresponding orbit vector. -/
@[simp]
theorem gnsEquiv_apply_coe (a : A) :
    f.gnsEquiv π ξ hcyc hf (f.toPreGNS a : f.GNS) = π a ξ := by
  rw [← toGNS_apply]
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a

/-- The inverse GNS unitary takes an orbit vector to its algebra class. -/
@[simp]
theorem gnsEquiv_symm_apply (a : A) :
    (f.gnsEquiv π ξ hcyc hf).symm (π a ξ) = (f.toPreGNS a : f.GNS) := by
  apply (f.gnsEquiv π ξ hcyc hf).injective
  simp

/-- The GNS unitary intertwines the canonical representation with the given one. -/
@[simp]
theorem gnsEquiv_intertwines (a : A) (v : f.GNS) :
    f.gnsEquiv π ξ hcyc hf (f.gnsNonUnitalStarAlgHom a v) =
      π a (f.gnsEquiv π ξ hcyc hf v) := by
  refine f.denseRange_toGNS.induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro b
    simp [toGNS_apply, map_mul]

/-- The inverse GNS unitary intertwines the given representation with the canonical one. -/
@[simp]
theorem gnsEquiv_symm_intertwines (a : A) (w : H) :
    (f.gnsEquiv π ξ hcyc hf).symm (π a w) =
      f.gnsNonUnitalStarAlgHom a ((f.gnsEquiv π ξ hcyc hf).symm w) := by
  apply (f.gnsEquiv π ξ hcyc hf).injective
  simp

/-- Agreement on algebra classes uniquely determines the GNS unitary. -/
theorem gnsEquiv_unique (U : f.GNS ≃ₗᵢ[ℂ] H)
    (hU : ∀ a, U (f.toGNS a) = π a ξ) : U = f.gnsEquiv π ξ hcyc hf := by
  ext v
  exact congrFun (f.denseRange_toGNS.equalizer U.continuous
    (f.gnsEquiv π ξ hcyc hf).continuous (by funext a; simpa using hU a)) v

end PositiveLinearMap

namespace PositiveLinearMap

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (f : A →ₚ[ℂ] ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (hcyc : DenseRange (fun a : A => π a ξ))
  (hf : ∀ a, inner ℂ ξ (π a ξ) = f a)

/-- The GNS unitary intertwines the unital canonical representation with the given one. -/
-- Rewrite before `gnsStarAlgHom_apply` replaces the unital representation in the argument.
@[simp↓]
theorem gnsEquiv_intertwines_unital (a : A) (v : f.GNS) :
    f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf (f.gnsStarAlgHom a v) =
      π a (f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf v) :=
  f.gnsEquiv_intertwines π.toNonUnitalStarAlgHom ξ hcyc hf a v

/-- For a unital representation the GNS unitary preserves the distinguished cyclic vector. -/
@[simp]
theorem gnsEquiv_apply_gnsVector :
    f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf f.gnsVector = ξ := by
  simpa [toGNS_apply, gnsVector_def] using
    f.gnsEquiv_apply_coe π.toNonUnitalStarAlgHom ξ hcyc hf 1

/-- The inverse GNS unitary intertwines the given unital representation with the canonical one. -/
@[simp]
theorem gnsEquiv_symm_intertwines_unital (a : A) (w : H) :
    (f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf).symm (π a w) =
      f.gnsStarAlgHom a ((f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf).symm w) :=
  f.gnsEquiv_symm_intertwines π.toNonUnitalStarAlgHom ξ hcyc hf a w

/-- The inverse GNS unitary sends the given cyclic vector to the canonical one. -/
@[simp]
theorem gnsEquiv_symm_apply_self :
    (f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf).symm ξ = f.gnsVector := by
  apply (f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf).injective
  simp

include hcyc hf in
/-- A cyclic unital vector realization of a positive functional has a unique unitary
intertwiner from GNS that sends the canonical cyclic vector to the given vector. -/
theorem existsUnique_gnsEquiv :
    ∃! U : f.GNS ≃ₗᵢ[ℂ] H, U f.gnsVector = ξ ∧
      ∀ (a : A) (v : f.GNS), U (f.gnsStarAlgHom a v) = π a (U v) := by
  refine ⟨f.gnsEquiv π.toNonUnitalStarAlgHom ξ hcyc hf, ⟨?_, ?_⟩, ?_⟩
  · exact f.gnsEquiv_apply_gnsVector π ξ hcyc hf
  · exact f.gnsEquiv_intertwines_unital π ξ hcyc hf
  · rintro U ⟨hvec, hinter⟩
    apply f.gnsEquiv_unique π.toNonUnitalStarAlgHom ξ hcyc hf U
    intro a
    simpa [hvec] using hinter a f.gnsVector

end PositiveLinearMap
