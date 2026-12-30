/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.Module.Projective.Vanishing
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.Projection

/-!
# Weights of the Lie algebra of a closed subgroup

Let a diagonalizable group `D(M)` map to a closed subgroup `K` of an affine group `G`. The adjoint
action of `D(M)` on `Lie G` preserves `Lie K`, so `Lie K` is the sum of its intersections with the
weight spaces of `Lie G`.

Over a commutative ring `R` for which the cotangent spaces of `G` and `K` are finite projective,
`Lie K` is a direct summand of `Lie G` that is preserved by the projections onto the weight spaces.
If the spectrum of `R` is connected, it follows that a weight space `𝔤_α` lies in `Lie K` as soon as
its scalar extension to one nonzero `R`-algebra lies in that of `Lie K`. For a Borel subgroup `K`
this says that the positive roots can be read off after any base change, for instance on one fibre.

## Main declarations

* `TauCeti.HopfIdeal.lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace`: the weight
  decomposition of the Lie algebra of a closed subgroup.
* `Derivation.isComplemented_range_dualCotangentMap`: the Lie algebra of a closed subgroup is a
  direct summand.
* `BialgHom.projection_dualCotangentMap`: the differential of a homomorphism commutes with the
  projections onto the weight spaces.
* `Derivation.adjointWeightSpace_le_range_dualCotangentMap_of_baseChange_le` and
  `TauCeti.HopfIdeal.adjointWeightSpace_le_comap_lieSubalgebra_of_baseChange_le`: over a ring with
  connected spectrum, containment of a weight space in the Lie algebra of a closed subgroup can be
  tested after base change to one nonzero ring.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 12.
-/

public section

open Module
open scoped TensorProduct

universe u

namespace Derivation

open TauCeti

/-- **The Lie algebra of a closed subgroup is a direct summand**, if its cotangent space is
projective. The closed subgroup is given by the surjection `φ` of coordinate algebras. -/
theorem isComplemented_range_dualCotangentMap {R H L : Type*} [CommRing R] [CommRing H]
    [Bialgebra R H] [CommRing L] [Bialgebra R L]
    [Module.Projective R (Bialgebra.CotangentSpace R L)]
    {φ : H →ₐc[R] L} (hφ : Function.Surjective φ) :
    IsComplemented (LinearMap.range (dualCotangentMap φ)) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Bialgebra.cotangentSpaceMap φ)
    LinearMap.id (Bialgebra.cotangentSpaceMap_surjective hφ)
  rw [dualCotangentMap_eq_dualMap]
  refine ⟨_, LinearMap.isCompl_range_ker_of_leftInverse (g := s.dualMap) fun y ↦ ?_⟩
  rw [← LinearMap.comp_apply, LinearMap.dualMap_comp_dualMap, hs, LinearMap.dualMap_id,
    LinearMap.id_apply]

variable {R H L M : Type u} [CommRing R] [CommRing H] [CommRing L] [HopfAlgebra R H]
  [HopfAlgebra R L] [CommGroup M]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Finite R (Bialgebra.CotangentSpace R L)]
  [Module.Projective R (Bialgebra.CotangentSpace R L)]

/-- **The differential of a homomorphism `Spec L → Spec H` commutes with the projections onto the
weight spaces** of a diagonalizable group `D(M)` mapping to `Spec L`. -/
theorem _root_.BialgHom.projection_dualCotangentMap (φ : H →ₐc[R] L)
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M) (y : Dual R (Bialgebra.CotangentSpace R L)) :
    (adjointWeightSpace (π.comp φ) α).projection _ (isCompl_adjointWeightSpace (π.comp φ) α)
        (dualCotangentMap φ y) =
      dualCotangentMap φ ((adjointWeightSpace π α).projection _
        (isCompl_adjointWeightSpace π α) y) := by
  have h (β : M) : adjointWeightSpace π β ≤
      (adjointWeightSpace (π.comp φ) β).comap (dualCotangentMap φ) := fun _ hx ↦
    φ.dualCotangentMap_mem_adjointWeightSpace π β hx
  have hne : ⨆ (β) (_ : β ≠ α), adjointWeightSpace π β ≤
      (⨆ (β) (_ : β ≠ α), adjointWeightSpace (π.comp φ) β).comap (dualCotangentMap φ) :=
    iSup₂_le fun β hβ ↦ (h β).trans (Submodule.comap_mono
      (le_iSup₂ (f := fun β (_ : β ≠ α) ↦ adjointWeightSpace (π.comp φ) β) β hβ))
  exact Submodule.projection_map_apply_of_mem _ _ (dualCotangentMap φ).toAddMonoidHom
    (fun _ hx ↦ h α hx) (fun _ hx ↦ hne hx) y

omit [Module.Finite R (Bialgebra.CotangentSpace R L)] in
/-- **Containment of a weight space in the Lie algebra of a closed subgroup can be tested after
base change to one nonzero ring.** Let `φ : H → L` be the coordinate map of a closed subgroup over a
ring with connected spectrum, containing the image of a diagonalizable group `D(M)`. If the scalar
extension of the weight space `𝔤_α` lies in that of the Lie algebra of the subgroup, then `𝔤_α` lies
in the Lie algebra of the subgroup. -/
theorem adjointWeightSpace_le_range_dualCotangentMap_of_baseChange_le
    [PreconnectedSpace (PrimeSpectrum R)] (S : Type*) [Ring S] [Algebra R S] [Nontrivial S]
    {φ : H →ₐc[R] L} (hφ : Function.Surjective φ) (π : L →ₐc[R] MonoidAlgebra R M) (α : M)
    (h : (adjointWeightSpace (π.comp φ) α).baseChange S ≤
      (LinearMap.range (dualCotangentMap φ)).baseChange S) :
    adjointWeightSpace (π.comp φ) α ≤ LinearMap.range (dualCotangentMap φ) := by
  have : Module.Finite R (Bialgebra.CotangentSpace R L) :=
    .of_surjective _ (Bialgebra.cotangentSpaceMap_surjective hφ)
  have hc := isCompl_adjointWeightSpace (π.comp φ) α
  rw [← Submodule.range_projection hc] at h ⊢
  refine LinearMap.IsIdempotentElem.range_le_of_baseChange_le
    (isComplemented_range_dualCotangentMap hφ) (Submodule.isIdempotentElem_projection hc) ?_ h
  rintro _ ⟨y, rfl⟩
  exact ⟨_, (φ.projection_dualCotangentMap π α y).symm⟩

end Derivation

namespace TauCeti.HopfIdeal

section CommRing

variable {R H M : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup M]

/-- Under cotangent duality, the Lie algebra of a closed subgroup is the image of the differential
of its inclusion. -/
theorem comap_cotangentLinearEquiv_lieSubalgebra (I : HopfIdeal R H) :
    (I.lieSubalgebra (B := R)).toSubmodule.comap
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap =
      LinearMap.range
        (Derivation.dualCotangentMap (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) := by
  ext x
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LieSubalgebra.mem_toSubmodule,
    I.lieSubalgebra_eq_range, LieHom.mem_range, LinearMap.mem_range,
    ← (Derivation.cotangentLinearEquiv (R := R) (B := R)).toEquiv.exists_congr_right]
  refine exists_congr fun y ↦ ?_
  rw [← (Derivation.cotangentLinearEquiv (R := R) (B := R)).injective.eq_iff,
    Derivation.cotangentLinearEquiv_dualCotangentMap, ← I.quotientLieHom_apply,
    LinearEquiv.coe_toEquiv]

/-- **Containment of a weight space in the Lie algebra of a closed subgroup can be tested after
base change to one nonzero ring**, for a closed subgroup cut out by a Hopf ideal `I`. The hypothesis
`hπ` says that `π : D(M) → G` factors through the subgroup. -/
theorem adjointWeightSpace_le_comap_lieSubalgebra_of_baseChange_le
    [PreconnectedSpace (PrimeSpectrum R)] (S : Type*) [Ring S] [Algebra R S] [Nontrivial S]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (I : HopfIdeal R H)
    [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
    (π : H →ₐc[R] MonoidAlgebra R M) (hπ : ∀ x ∈ I, π x = 0) (α : M)
    (h : (Derivation.adjointWeightSpace π α).baseChange S ≤
      ((I.lieSubalgebra (B := R)).toSubmodule.comap
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap).baseChange S) :
    Derivation.adjointWeightSpace π α ≤ (I.lieSubalgebra (B := R)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  have hq : Function.Surjective (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal) :=
    Ideal.Quotient.mk_surjective
  have hπ' := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal π fun x hx ↦ hπ x hx
  rw [comap_cotangentLinearEquiv_lieSubalgebra, ← hπ'] at h ⊢
  exact Derivation.adjointWeightSpace_le_range_dualCotangentMap_of_baseChange_le S hq _ α h

end CommRing

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommGroup M]

/-- **The Lie algebra of a closed subgroup is the sum of its intersections with the adjoint weight
spaces** of a diagonalizable group mapping to it. The ideal `I` cuts out the closed subgroup, and
`hπ` says that `π : D(M) → G` factors through it. -/
theorem lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace (I : HopfIdeal k H)
    (π : H →ₐc[k] MonoidAlgebra k M) (hπ : ∀ x ∈ I, π x = 0) :
    (I.lieSubalgebra (B := k)).toSubmodule =
      ⨆ α : M, (I.lieSubalgebra (B := k)).toSubmodule ⊓
        (Derivation.adjointWeightSpace π α).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) :
            Dual k (Bialgebra.CotangentSpace k H) →ₗ[k]
              Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let π' : H ⧸ I.toIdeal →ₐc[k] MonoidAlgebra k M :=
    Bialgebra.Quotient.liftBialgHom I.toIdeal π fun x hx ↦ hπ x hx
  have hπ' : π'.comp q = π := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal π _
  intro d hd
  obtain ⟨d', rfl⟩ := (LieHom.mem_range _ _).mp (I.lieSubalgebra_eq_range (B := k) ▸ hd)
  obtain ⟨y, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (B := k)).surjective d'
  have hy : y ∈ ⨆ α, Derivation.adjointWeightSpace π' α := by
    rw [(Derivation.isInternal_adjointWeightSpace π').submodule_iSup_eq_top]
    exact Submodule.mem_top
  let F := (I.quotientLieHom (B := k)).toLinearMap ∘ₗ
    (Derivation.cotangentLinearEquiv (R := k) (A := H ⧸ I.toIdeal) (B := k)).toLinearMap
  suffices h : (⨆ α, Derivation.adjointWeightSpace π' α).map F ≤ _ from h ⟨y, hy, rfl⟩
  rw [Submodule.map_iSup]
  refine iSup_mono fun α ↦ ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨I.lieSubalgebra_eq_range (B := k) ▸ LieHom.mem_range_self _ _,
    Derivation.dualCotangentMap q z, ?_, ?_⟩
  · rw [← hπ']
    exact BialgHom.dualCotangentMap_mem_adjointWeightSpace q π' α hz
  · exact (Derivation.cotangentLinearEquiv_dualCotangentMap q z).trans
      (I.quotientLieHom_apply _).symm

end TauCeti.HopfIdeal
