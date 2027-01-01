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
import TauCeti.LinearAlgebra.LinearMap.Range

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
* `TauCeti.HopfIdeal.map_adjointWeightSpace_liftBialgHom`: the weight spaces of `Lie K` are its
  intersections with those of `Lie G`.
* `TauCeti.HopfIdeal.mem_nontrivialAdjointWeights_liftBialgHom_iff_of_lieSubalgebra_eq`: the
  nontrivial weights of `Lie K`, if `Lie K` is a sum of weight spaces of `Lie G`.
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

variable {R H L M : Type*} [CommRing R] [CommRing H] [CommRing L] [HopfAlgebra R H]
  [HopfAlgebra R L] [CommGroup M]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- A nonzero vector of weight `α` lies in the sum of the weight spaces for the characters with the
property `p` exactly when `α` has this property. -/
theorem cotangentLinearEquiv_mem_map_iSup_adjointWeightSpace_iff (π : H →ₐc[R] MonoidAlgebra R M)
    {p : M → Prop} {α : M} {x : Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ adjointWeightSpace π α) (hx₀ : x ≠ 0) :
    cotangentLinearEquiv (R := R) (A := H) (B := R) x ∈
        (⨆ (β) (_ : p β), adjointWeightSpace π β).map
          (cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap ↔ p α := by
  classical
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  refine ⟨fun h ↦ by_contra fun hα ↦ hx₀ ?_,
    fun h ↦ Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem h hx)⟩
  exact Submodule.disjoint_def.mp
    ((isInternal_adjointWeightSpace π).submodule_iSupIndep.disjoint_biSup (y := {β | p β}) hα) x
      hx h

variable [Module.Projective R (Bialgebra.CotangentSpace R L)]

/-- **Containment of a weight space in the Lie algebra of a closed subgroup can be tested after
base change to one nonzero ring.** Let `φ : H → L` be the coordinate map of a closed subgroup over a
ring with connected spectrum, containing the image of a diagonalizable group `D(M)`. If the scalar
extension of the weight space `𝔤_α` lies in that of the Lie algebra of the subgroup, then `𝔤_α` lies
in the Lie algebra of the subgroup. Of the closed immersion only the surjectivity of the cotangent
map is used. -/
theorem adjointWeightSpace_le_range_dualCotangentMap_of_baseChange_le
    [PreconnectedSpace (PrimeSpectrum R)] (S : Type*) [Ring S] [Algebra R S] [Nontrivial S]
    {φ : H →ₐc[R] L} (hφ : Function.Surjective (Bialgebra.cotangentSpaceMap φ))
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M)
    (h : (adjointWeightSpace (π.comp φ) α).baseChange S ≤
      (LinearMap.range (dualCotangentMap φ)).baseChange S) :
    adjointWeightSpace (π.comp φ) α ≤ LinearMap.range (dualCotangentMap φ) := by
  have : Module.Finite R (Bialgebra.CotangentSpace R L) :=
    .of_surjective _ hφ
  have hc := (π.comp φ).isCompl_adjointWeightSpace α
  rw [← Submodule.range_projection hc] at h ⊢
  exact LinearMap.IsIdempotentElem.range_le_of_baseChange_le
    (isComplemented_range_dualCotangentMap hφ) (Submodule.isIdempotentElem_projection hc)
    (LinearMap.range_le_comap_range_of_comp_eq
      (LinearMap.ext (φ.projection_dualCotangentMap π α))) h

end Derivation

namespace TauCeti.HopfIdeal

section CommRing

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup M]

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
  have hq : Function.Surjective (Bialgebra.cotangentSpaceMap
      (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) :=
    Bialgebra.cotangentSpaceMap_surjective Ideal.Quotient.mk_surjective
  have hπ' := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal π fun x hx ↦ hπ x hx
  rw [I.comap_cotangentLinearEquiv_lieSubalgebra, ← hπ'] at h ⊢
  exact Derivation.adjointWeightSpace_le_range_dualCotangentMap_of_baseChange_le S hq _ α h

end CommRing

section Lift

variable {R H M : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup M]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (I : HopfIdeal R H)
  [Module.Finite R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
  [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
  (π : H →ₐc[R] MonoidAlgebra R M) (hπ : I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom)

/-- **The weight spaces of the Lie algebra of a closed subgroup** are its intersections with the
weight spaces of the Lie algebra of `G`. The ideal `I` cuts out the closed subgroup, and `hπ` says
that `π : D(M) → G` factors through it. -/
theorem map_adjointWeightSpace_liftBialgHom (α : M) :
    (Derivation.adjointWeightSpace (Bialgebra.Quotient.liftBialgHom I.toIdeal π hπ) α).map
        (Derivation.dualCotangentMap (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) =
      Derivation.adjointWeightSpace π α ⊓ (I.lieSubalgebra (B := R)).toSubmodule.comap
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  have hcomap : Derivation.adjointWeightSpace (Bialgebra.Quotient.liftBialgHom I.toIdeal π hπ) α =
      (Derivation.adjointWeightSpace π α).comap
        (Derivation.dualCotangentMap (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) := by
    ext y
    rw [Submodule.mem_comap, ← Derivation.dualCotangentMap_mem_adjointWeightSpace_iff _
      (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal),
      Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom]
  rw [hcomap, Submodule.map_comap_eq, I.comap_cotangentLinearEquiv_lieSubalgebra, inf_comm]

/-- **The nontrivial weights of the Lie algebra of a closed subgroup** `K`, if `Lie K` is the sum of
the weight spaces of `Lie G` for the characters with the property `p`: they are the nontrivial
weights of `Lie G` with this property. -/
theorem mem_nontrivialAdjointWeights_liftBialgHom_iff_of_lieSubalgebra_eq {p : M → Prop}
    (hI : (I.lieSubalgebra (B := R)).toSubmodule =
      (⨆ (β) (_ : p β), Derivation.adjointWeightSpace π β).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap) {α : M} :
    α ∈ Derivation.nontrivialAdjointWeights (Bialgebra.Quotient.liftBialgHom I.toIdeal π hπ) ↔
      α ∈ Derivation.nontrivialAdjointWeights π ∧ p α := by
  have hinj := (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    |>.dualCotangentMap_injective_of_surjective (Bialgebra.Quotient.mkBialgHom_surjective _)
  rw [Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights,
    ← (Submodule.map_injective_of_injective hinj).ne_iff, Submodule.map_bot,
    map_adjointWeightSpace_liftBialgHom, hI, and_assoc, Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx, hxI⟩, hx₀⟩
    exact ⟨⟨x, hx, hx₀⟩,
      (Derivation.cotangentLinearEquiv_mem_map_iSup_adjointWeightSpace_iff π hx hx₀).mp hxI⟩
  · rintro ⟨⟨x, hx, hx₀⟩, hα⟩
    exact ⟨x, ⟨hx,
      (Derivation.cotangentLinearEquiv_mem_map_iSup_adjointWeightSpace_iff π hx hx₀).mpr hα⟩, hx₀⟩

end Lift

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
