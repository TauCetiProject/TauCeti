/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.FieldTheory.KrullTopology

/-!
# Restriction to the abelianized absolute Galois group

Let `M` be an algebraically closed extension of a field `K`, for example `M = ℂ` for a subfield `K`
of `ℂ`. An automorphism `σ` of `M` over `K` restricts to an algebraic closure of `K` along any
embedding `Kᵃˡᵍ → M` over `K`. Two embeddings differ by an element of the absolute Galois group
`G_K`, and so the restrictions along them are conjugate in `G_K`. Their class in the topological
abelianization `G_K^ab` therefore does not depend on the embedding. This defines a canonical
surjective homomorphism `Gal(M/K) → G_K^ab`.

## Main definitions

* `TauCeti.absoluteGaloisGroupAbelianizationRestrict K M`: the homomorphism `Gal(M/K) →* G_K^ab`.

## Main results

* `TauCeti.absoluteGaloisGroupAbelianizationRestrict_eq_mk`: its value is the class of the
  restriction along any embedding `Kᵃˡᵍ → M` over `K`.
* `TauCeti.absoluteGaloisGroupAbelianizationRestrict_restrictScalars`: compatibility with towers of
  base fields.
* `TauCeti.absoluteGaloisGroupAbelianizationRestrict_surjective` and
  `TauCeti.continuous_absoluteGaloisGroupAbelianizationRestrict`: it is surjective and continuous.
-/

public section

namespace TauCeti

noncomputable section

variable (K M : Type*) [Field K] [Field M] [Algebra K M] [IsAlgClosed M]

/-- **Restriction to the abelianized absolute Galois group.** For an algebraically closed extension
`M` of `K`, the canonical homomorphism `Gal(M/K) →* G_K^ab`. It sends `σ` to the class of the
restriction of `σ` along any embedding `Kᵃˡᵍ → M` over `K`
(`absoluteGaloisGroupAbelianizationRestrict_eq_mk`). -/
def absoluteGaloisGroupAbelianizationRestrict :
    Gal(M/K) →* Field.absoluteGaloisGroupAbelianization K :=
  (QuotientGroup.mk' _).comp
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] M).restrictNormalHom

variable {K M}

/-- The class in `G_K^ab` of the restriction of `σ` along an embedding `Kᵃˡᵍ → M` does not depend on
the embedding. -/
theorem absoluteGaloisGroupAbelianizationRestrict_eq_mk (τ : AlgebraicClosure K →ₐ[K] M)
    (σ : Gal(M/K)) :
    absoluteGaloisGroupAbelianizationRestrict K M σ =
      QuotientGroup.mk (s := (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)
        (τ.restrictNormalHom σ) := by
  obtain ⟨g, hg⟩ := τ.exists_comp_eq_of_normal (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] M)
  -- `Field.absoluteGaloisGroup K` is a plain definition with value `Gal(Kᵃˡᵍ/K)`, so the projection
  -- to `G_K^ab` is read here as a homomorphism out of `Gal(Kᵃˡᵍ/K)`.
  let π : Gal(AlgebraicClosure K/K) →* Field.absoluteGaloisGroupAbelianization K :=
    QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure
  change π ((IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] M).restrictNormalHom σ) =
    π (τ.restrictNormalHom σ)
  rw [← hg, AlgHom.restrictNormalHom_comp, map_mul, map_mul, map_inv, inv_mul_cancel_comm]

/-- For `M = Kᵃˡᵍ`, the map `Gal(M/K) → G_K^ab` is the projection of `G_K` to its abelianization. -/
@[simp]
theorem absoluteGaloisGroupAbelianizationRestrict_algebraicClosure
    (σ : Field.absoluteGaloisGroup K) :
    absoluteGaloisGroupAbelianizationRestrict K (AlgebraicClosure K) σ = QuotientGroup.mk σ :=
  (absoluteGaloisGroupAbelianizationRestrict_eq_mk (AlgHom.id K _) σ).trans <|
    congrArg _ ((AlgHom.id K _).restrictNormalHom_eq_iff.2 fun _ ↦ rfl)

/-- The maps to `G_K^ab` are compatible with restriction along an embedding `M' → M` over `K` of a
normal algebraically closed extension `M'` of `K`. -/
@[simp]
theorem absoluteGaloisGroupAbelianizationRestrict_restrictNormalHom {M' : Type*} [Field M']
    [Algebra K M'] [IsAlgClosed M'] [Normal K M'] (f : M' →ₐ[K] M) (σ : Gal(M/K)) :
    absoluteGaloisGroupAbelianizationRestrict K M' (f.restrictNormalHom σ) =
      absoluteGaloisGroupAbelianizationRestrict K M σ := by
  let τ : AlgebraicClosure K →ₐ[K] M' := IsAlgClosed.lift
  rw [absoluteGaloisGroupAbelianizationRestrict_eq_mk τ,
    absoluteGaloisGroupAbelianizationRestrict_eq_mk (f.comp τ),
    AlgHom.restrictNormalHom_restrictNormalHom]

/-- **Towers.** For `K ⊆ L ⊆ M`, restriction to `G_K^ab` of an automorphism of `M` over `L` is
restriction to `G_L^ab` followed by the natural map `G_L^ab → G_K^ab`. -/
theorem absoluteGaloisGroupAbelianizationRestrict_restrictScalars {L : Type*} [Field L]
    [Algebra K L] [Algebra L M] [IsScalarTower K L M]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] (σ : Gal(M/L)) :
    absoluteGaloisGroupAbelianizationRestrict K M (σ.restrictScalars K) =
      TopologicalAbelianization.map (Field.absoluteGaloisGroup.mapOfAlgebra K L : _ →* _)
        (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous_toFun
        (absoluteGaloisGroupAbelianizationRestrict L M σ) := by
  let τ : AlgebraicClosure L →ₐ[L] M := IsAlgClosed.lift
  let ρ : Field.absoluteGaloisGroup L := τ.restrictNormalHom σ
  let τ' : AlgebraicClosure K →ₐ[K] M :=
    (τ.restrictScalars K).comp (IsScalarTower.toAlgHom K _ (AlgebraicClosure L))
  rw [absoluteGaloisGroupAbelianizationRestrict_eq_mk τ,
    absoluteGaloisGroupAbelianizationRestrict_eq_mk τ']
  refine (congrArg _ (τ'.restrictNormalHom_eq_iff.2 fun x ↦ ?_)).trans
    (TopologicalAbelianization.map_mk _ _ ρ).symm
  refine (τ.restrictNormalHom_commutes σ _).symm.trans (congrArg τ ?_)
  exact (absoluteGaloisGroup_mapOfAlgebra_commutes K L ρ x).symm

/-- Every element of `G_K^ab` is the restriction of an automorphism of `M` over `K`. -/
theorem absoluteGaloisGroupAbelianizationRestrict_surjective :
    Function.Surjective (absoluteGaloisGroupAbelianizationRestrict K M) := by
  intro γ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  let τ : AlgebraicClosure K →ₐ[K] M := IsAlgClosed.lift
  let g' : Gal(AlgebraicClosure K/K) := g
  obtain ⟨σ, hσ⟩ := τ.exists_algEquiv_comp_eq_of_isAlgebraic
    (τ.comp (g' : AlgebraicClosure K →ₐ[K] AlgebraicClosure K))
  refine ⟨σ, (absoluteGaloisGroupAbelianizationRestrict_eq_mk τ σ).trans ?_⟩
  exact congrArg _ (τ.restrictNormalHom_eq_iff.2 (AlgHom.congr_fun hσ))

variable (K M) in
/-- The map `Gal(M/K) → G_K^ab` is continuous for the Krull topology of `M/K`. -/
theorem continuous_absoluteGaloisGroupAbelianizationRestrict :
    Continuous (absoluteGaloisGroupAbelianizationRestrict K M) := by
  let τ : AlgebraicClosure K →ₐ[K] M := IsAlgClosed.lift
  have h : ⇑τ.restrictNormalHom =
      τ.equivFieldRange.symm.autCongr ∘ AlgEquiv.restrictNormalHom τ.fieldRange := funext fun σ ↦
    τ.restrictNormalHom_eq_iff.2 fun x ↦ by
      rw [Function.comp_apply, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
        AlgEquiv.symm_symm, AlgHom.apply_equivFieldRange_symm_apply]
      exact (AlgEquiv.restrictNormal_commutes σ τ.fieldRange (τ.equivFieldRange x)).symm
  have hτ : Continuous τ.restrictNormalHom := h ▸
    τ.equivFieldRange.symm.continuous_autCongr.comp (InfiniteGalois.restrictNormalHom_continuous _)
  exact ((QuotientGroup.continuous_mk
    (N := (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)).comp hτ).congr fun σ ↦
      (absoluteGaloisGroupAbelianizationRestrict_eq_mk τ σ).symm

end

end TauCeti
