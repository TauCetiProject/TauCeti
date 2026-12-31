/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Ideal
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Idealizer
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Analysis.InnerProductSpace.RankOne

/-!
# The multiplier algebra of the compact operators

For a complex Hilbert space `H`, the multiplier algebra of the C⋆-algebra `K(H)` of compact
operators (`TauCeti.compactOperatorIdeal ℂ H`) is the algebra of bounded operators on `H`:
`TauCeti.compactOperatorIdeal.multiplierStarAlgEquiv H :
𝓜(ℂ, compactOperatorIdeal ℂ H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)`.

* The operator `T` of a multiplier `m` satisfies `T * K = m.fst K` and `K * T = m.snd K` for every
  compact `K` (`DoubleCentralizer.multiplierStarAlgEquiv_mul_coe`,
  `DoubleCentralizer.coe_mul_multiplierStarAlgEquiv`).
* A bounded operator `T` acts on `K(H)` by composition on both sides
  (`ContinuousLinearMap.coe_multiplierStarAlgEquiv_symm_apply_fst_apply`,
  `ContinuousLinearMap.coe_multiplierStarAlgEquiv_symm_apply_snd_apply`).
* On `K(H)` the isomorphism is the inclusion into the bounded operators
  (`TauCeti.compactOperatorIdeal.multiplierStarAlgEquiv_coe`), and the multiplier of a bounded
  operator lies in `K(H)` exactly when the operator is compact
  (`ContinuousLinearMap.multiplierStarAlgEquiv_symm_mem_range_coe_iff`). In particular the unit
  lies in `K(H)` exactly when `H` is finite-dimensional
  (`TauCeti.compactOperatorIdeal.one_mem_coeTwoSidedIdeal_iff`).

As a star isomorphism of C⋆-algebras it is isometric (`StarAlgEquiv.norm_map`).

## Implementation notes

The isomorphism is the extension to multipliers (`NonUnitalStarAlgHom.multiplierExtension`) of the
inclusion `K(H) → B(H)`, a faithful nondegenerate representation of `K(H)` on `H`. Its range is the
idealizer of `K(H)` in `B(H)`, which is everything because `K(H)` is an ideal. The analogous
statement for the module-compact operators of a Hilbert C⋆-module is
`TauCeti.AdjointableMap.multiplierStarAlgEquiv`.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras*,
  II.7.3.12.
* Gerard J. Murphy, *C\*-Algebras and Operator Theory*, §3.1.
-/

public section

noncomputable section

open TauCeti
open scoped MultiplierAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TauCeti.compactOperatorIdeal

/-! ### Shortcut instances

The general instance search for the scalar action on `𝓜(ℂ, K(H))` tries to see `K(H)` as an ideal of
a commutative C⋆-algebra (`TwoSidedIdeal.nonUnitalCommCStarAlgebra`). Rejecting this for
`H →L[ℂ] H` is so slow that the search exceeds the default heartbeat limit, and the statements below
do not elaborate. The two instances here are the ones that the search would find. -/

/-- The complex vector space structure of `𝓜(ℂ, K(H))`, as a shortcut for instance search. -/
instance instModuleMultiplier : Module ℂ 𝓜(ℂ, compactOperatorIdeal ℂ H) :=
  DoubleCentralizer.instModule

/-- The complex scalar action on `𝓜(ℂ, K(H))`, as a shortcut for instance search. -/
instance instSMulMultiplier : SMul ℂ 𝓜(ℂ, compactOperatorIdeal ℂ H) :=
  DoubleCentralizer.instSMul

/-! ### The isomorphism with the bounded operators -/

/-- The inclusion `K(H) → B(H)` is a nondegenerate representation of `K(H)` on `H`. -/
theorem isNondegenerate_starAlgHom : (compactOperatorIdeal ℂ H).starAlgHom.IsNondegenerate := by
  refine NonUnitalStarAlgHom.isNondegenerate_iff_forall_apply_eq_zero.2 fun ξ h => ?_
  simpa using h ⟨InnerProductSpace.rankOne ℂ ξ ξ,
    mem_compactOperatorIdeal.2 (InnerProductSpace.isCompactOperator_rankOne ξ ξ)⟩

private theorem bijective_multiplierExtension : Function.Bijective
    ((compactOperatorIdeal ℂ H).starAlgHom.multiplierExtension isNondegenerate_starAlgHom) := by
  refine ⟨NonUnitalStarAlgHom.multiplierExtension_injective _
    (compactOperatorIdeal ℂ H).starAlgHom_injective, fun T => ?_⟩
  have hT : T ∈ ((compactOperatorIdeal ℂ H).starAlgHom.multiplierExtension
      isNondegenerate_starAlgHom).range := by
    rw [NonUnitalStarAlgHom.range_multiplierExtension_eq_idealizer _
        (compactOperatorIdeal ℂ H).starAlgHom_injective, TwoSidedIdeal.range_starAlgHom,
      NonUnitalStarSubalgebra.idealizer_eq_top_iff.2
        (compactOperatorIdeal ℂ H).mul_mem_toNonUnitalStarSubalgebra]
    exact StarSubalgebra.mem_top
  rwa [← SetLike.mem_coe, StarAlgHom.coe_range] at hT

variable (H) in
/-- **The multiplier algebra of the compact operators** (Blackadar II.7.3.12). The multiplier
algebra of the C⋆-algebra of compact operators on a complex Hilbert space `H` is star-isomorphic to
the algebra of bounded operators on `H`; a bounded operator acts by composition. -/
def multiplierStarAlgEquiv : 𝓜(ℂ, compactOperatorIdeal ℂ H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  StarAlgEquiv.ofBijective
    ((compactOperatorIdeal ℂ H).starAlgHom.multiplierExtension isNondegenerate_starAlgHom)
    bijective_multiplierExtension

end TauCeti.compactOperatorIdeal

namespace DoubleCentralizer

open TauCeti.compactOperatorIdeal

/-- The operator of a multiplier of `K(H)` is its image under the extension to multipliers of the
representation of `K(H)` on `H`. -/
theorem multiplierStarAlgEquiv_apply (m : 𝓜(ℂ, compactOperatorIdeal ℂ H)) :
    multiplierStarAlgEquiv H m = (compactOperatorIdeal ℂ H).starAlgHom.multiplierExtension
      isNondegenerate_starAlgHom m := by
  rw [multiplierStarAlgEquiv, StarAlgEquiv.ofBijective_apply]

/-- **The operator of a multiplier.** The product of the operator of a multiplier `m` with a compact
operator `K` is `m.fst K`. -/
@[simp]
theorem multiplierStarAlgEquiv_mul_coe (m : 𝓜(ℂ, compactOperatorIdeal ℂ H))
    (K : compactOperatorIdeal ℂ H) :
    multiplierStarAlgEquiv H m * (K : H →L[ℂ] H) = m.fst K := by
  rw [multiplierStarAlgEquiv_apply, ← TwoSidedIdeal.starAlgHom_apply,
    NonUnitalStarAlgHom.multiplierExtension_mul_eq_fst, TwoSidedIdeal.starAlgHom_apply]

/-- The product of a compact operator `K` with the operator of a multiplier `m` is `m.snd K`. -/
@[simp]
theorem coe_mul_multiplierStarAlgEquiv (m : 𝓜(ℂ, compactOperatorIdeal ℂ H))
    (K : compactOperatorIdeal ℂ H) :
    (K : H →L[ℂ] H) * multiplierStarAlgEquiv H m = m.snd K := by
  rw [multiplierStarAlgEquiv_apply, ← TwoSidedIdeal.starAlgHom_apply,
    NonUnitalStarAlgHom.mul_multiplierExtension_eq_snd, TwoSidedIdeal.starAlgHom_apply]

/-- The operator of a multiplier `m` sends `K x`, for a compact operator `K`, to `m.fst K x`. -/
@[simp]
theorem multiplierStarAlgEquiv_apply_coe_apply (m : 𝓜(ℂ, compactOperatorIdeal ℂ H))
    (K : compactOperatorIdeal ℂ H) (x : H) :
    multiplierStarAlgEquiv H m ((K : H →L[ℂ] H) x) = (m.fst K : H →L[ℂ] H) x := by
  rw [← multiplierStarAlgEquiv_mul_coe, mul_apply_eq_comp]

end DoubleCentralizer

namespace TauCeti.compactOperatorIdeal

/-- On `K(H)` the isomorphism is the inclusion into the bounded operators. -/
@[simp]
theorem multiplierStarAlgEquiv_coe (K : compactOperatorIdeal ℂ H) :
    multiplierStarAlgEquiv H (K : 𝓜(ℂ, compactOperatorIdeal ℂ H)) = K := by
  rw [DoubleCentralizer.multiplierStarAlgEquiv_apply, NonUnitalStarAlgHom.multiplierExtension_coe,
    TwoSidedIdeal.starAlgHom_apply]

/-- The multiplier of a compact operator is that operator. -/
@[simp]
theorem multiplierStarAlgEquiv_symm_coe (K : compactOperatorIdeal ℂ H) :
    (multiplierStarAlgEquiv H).symm (K : H →L[ℂ] H) = (K : 𝓜(ℂ, compactOperatorIdeal ℂ H)) :=
  (StarAlgEquiv.symm_apply_eq _).2 (multiplierStarAlgEquiv_coe K).symm

end TauCeti.compactOperatorIdeal

namespace ContinuousLinearMap

open TauCeti.compactOperatorIdeal

/-- The multiplier of a bounded operator `T` composes with `T` on the left. -/
@[simp]
theorem coe_multiplierStarAlgEquiv_symm_apply_fst_apply (T : H →L[ℂ] H)
    (K : compactOperatorIdeal ℂ H) :
    (((multiplierStarAlgEquiv H).symm T).fst K : H →L[ℂ] H) = T * K := by
  rw [← DoubleCentralizer.multiplierStarAlgEquiv_mul_coe, StarAlgEquiv.apply_symm_apply]

/-- The multiplier of a bounded operator `T` composes with `T` on the right. -/
@[simp]
theorem coe_multiplierStarAlgEquiv_symm_apply_snd_apply (T : H →L[ℂ] H)
    (K : compactOperatorIdeal ℂ H) :
    (((multiplierStarAlgEquiv H).symm T).snd K : H →L[ℂ] H) = K * T := by
  rw [← DoubleCentralizer.coe_mul_multiplierStarAlgEquiv, StarAlgEquiv.apply_symm_apply]

/-- The inverse isomorphism `B(H) → 𝓜(ℂ, K(H))` is the canonical homomorphism from `B(H)` to the
multiplier algebra of its closed ideal `K(H)`. -/
theorem multiplierStarAlgEquiv_symm_apply (T : H →L[ℂ] H) :
    (multiplierStarAlgEquiv H).symm T = (compactOperatorIdeal ℂ H).multiplierHom T :=
  DoubleCentralizer.ext_fst fun K => Subtype.ext <| by
    rw [coe_multiplierStarAlgEquiv_symm_apply_fst_apply, TwoSidedIdeal.coe_multiplierHom_fst_apply]

/-- **Multipliers in `K(H)`.** The multiplier of a bounded operator `T` lies in `K(H)` exactly when
`T` is compact. -/
theorem multiplierStarAlgEquiv_symm_mem_range_coe_iff (T : H →L[ℂ] H) :
    (multiplierStarAlgEquiv H).symm T ∈ Set.range (DoubleCentralizer.coe ℂ) ↔
      IsCompactOperator T := by
  rw [← mem_compactOperatorIdeal]
  refine ⟨fun ⟨K, hK⟩ => ?_, fun hT => ⟨⟨T, hT⟩, (multiplierStarAlgEquiv_symm_coe ⟨T, hT⟩).symm⟩⟩
  rw [← (multiplierStarAlgEquiv H).apply_symm_apply T, ← hK, multiplierStarAlgEquiv_coe]
  exact K.property

end ContinuousLinearMap

namespace TauCeti.compactOperatorIdeal

/-- The unit of `𝓜(ℂ, K(H))` lies in `K(H)` exactly when `H` is finite-dimensional. -/
theorem one_mem_coeTwoSidedIdeal_iff :
    (1 : 𝓜(ℂ, compactOperatorIdeal ℂ H)) ∈
        DoubleCentralizer.coeTwoSidedIdeal ℂ (compactOperatorIdeal ℂ H) ↔
      FiniteDimensional ℂ H := by
  rw [DoubleCentralizer.mem_coeTwoSidedIdeal, ← Set.mem_range,
    ← map_one (multiplierStarAlgEquiv H).symm,
    ContinuousLinearMap.multiplierStarAlgEquiv_symm_mem_range_coe_iff]
  exact isCompactOperator_id_iff_finiteDimensional

end TauCeti.compactOperatorIdeal
