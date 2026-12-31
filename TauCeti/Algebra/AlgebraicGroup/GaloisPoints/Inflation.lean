/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.BaseChange
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Conjugation

/-!
# Inflation in the Galois cohomology of an affine group

Let `G` be an affine group over a field `k`, with coordinate Hopf algebra `A`, and let `τ : L → M`
be an embedding of extensions of `k`, with `L/k` normal. The restriction `Gal(M/k) → Gal(L/k)`
along `τ` and the map `G(L) → G(M)` induce the **inflation map**

`H¹(Gal(L/k), G(L)) → H¹(Gal(M/k), G(M))`

in continuous nonabelian cohomology. It does not depend on `τ`. If `M/k` is normal and `M/L` is
Galois, then inflation is injective.

Suppose moreover that `Gal(M/k)` acts continuously on the discrete group `G(M)`, for instance that
`G` is of finite type. Then the image of inflation consists of the classes that become trivial on
the subgroup of `Gal(M/k)` that fixes `L`. If `H¹(Gal(M/L), G_L(M))` is trivial, then inflation is
bijective: `H¹(Gal(M/k), G(M))` can be computed as `H¹(Gal(L/k), G(L))`. For `M` a separable closure
of `k` this is the cohomology of `G` over `k`.

Let now `M/k` be Galois and `G` arbitrary. A continuous cocycle of `Gal(M/k)` is trivial on an open
subgroup, so every class is inflated from a finite Galois extension of `k` in `M`. Hence
`H¹(Gal(M/k), G(M))` is trivial if every cocycle of every finite Galois extension of `k` is a
coboundary.

## Main definitions

* `TauCeti.GaloisPoints.infl`: the inflation map along an embedding `L → M`.
* `TauCeti.GaloisPoints.inflHom`: the inflation map as a homomorphism, for commutative `G`.

## Main results

* `TauCeti.GaloisPoints.infl_def` and `TauCeti.GaloisPoints.infl_mk`: inflation is the map induced
  by a compatible pair, and its value on the class of a cocycle.
* `TauCeti.GaloisPoints.infl_embedding_independent`: the inflation map does not depend on the
  embedding.
* `TauCeti.GaloisPoints.infl_id` and `TauCeti.GaloisPoints.infl_comp`: the identity and composition
  laws.
* `TauCeti.GaloisPoints.map_infl`: the inflation map is natural in `G`.
* `TauCeti.GaloisPoints.res_infl`: an inflated class is trivial on the subgroup that fixes `L`.
* `TauCeti.GaloisPoints.infl_injective`: the inflation map is injective.
* `TauCeti.GaloisPoints.mem_range_infl_iff`: the image of the inflation map.
* `TauCeti.GaloisPoints.infl_bijective`: the inflation map is bijective if `H¹(Gal(M/L), G_L(M))` is
  trivial.
* `TauCeti.GaloisPoints.exists_mem_range_infl_val`: every class is inflated from a finite Galois
  extension.
* `TauCeti.GaloisPoints.subsingleton_nonabelianH1_of_forall_finiteGaloisIntermediateField`:
  vanishing of `H¹` can be checked on finite Galois extensions.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8 and II.1.
-/

public section

open TensorProduct

namespace TauCeti.GaloisPoints

variable {k : Type*} {A : Type*} {L M : Type*} [Field k] [Semiring A] [_root_.HopfAlgebra k A]
  [Field L] [Algebra k L] [Field M] [Algebra k M]

variable [Normal k L]

section Inflation

variable (A) in
/-- Extension of scalars `G(L) → G(M)` is equivariant along the restriction `Gal(M/k) → Gal(L/k)`.
This is the compatibility that defines the inflation map. -/
theorem mapValue_restrictNormalContinuousMonoidHom_smul (τ : L →ₐ[k] M) (g : Gal(M/k))
    (x : GaloisPoints k A L) :
    mapValue A τ (τ.restrictNormalContinuousMonoidHom g • x) = g • mapValue A τ x :=
  mapValue_smul (fun y ↦ by simp) x

variable (A) in
/-- **Inflation** `H¹(Gal(L/k), G(L)) → H¹(Gal(M/k), G(M))` for the affine group `G = Spec A`, along
an embedding `τ : L → M` of extensions of `k` with `L/k` normal. It does not depend on `τ`, by
`infl_embedding_independent`. -/
noncomputable def infl (τ : L →ₐ[k] M) :
    NonabelianH1 Gal(L/k) (GaloisPoints k A L) → NonabelianH1 Gal(M/k) (GaloisPoints k A M) :=
  NonabelianH1.map τ.restrictNormalContinuousMonoidHom (mapValue A τ)
    (mapValue_restrictNormalContinuousMonoidHom_smul A τ)

/-- Inflation is the map in cohomology induced by the compatible pair of the restriction
`Gal(M/k) → Gal(L/k)` and the inclusion `G(L) → G(M)`. -/
theorem infl_def (τ : L →ₐ[k] M) :
    infl A τ = NonabelianH1.map τ.restrictNormalContinuousMonoidHom (mapValue A τ)
      (mapValue_restrictNormalContinuousMonoidHom_smul A τ) :=
  (rfl)

/-- The inflation of the class of a cocycle `c` is the class of the composite of the restriction to
`L`, of `c`, and of the inclusion `G(L) → G(M)`. This is not a `simp` lemma, so that lemmas about
the inflation of an arbitrary class also apply to the class of a cocycle. -/
theorem infl_mk (τ : L →ₐ[k] M) (c : NonabelianH1.Cocycle Gal(L/k) (GaloisPoints k A L)) :
    infl A τ (.mk c) = .mk (c.map τ.restrictNormalContinuousMonoidHom (mapValue A τ)
      (mapValue_restrictNormalContinuousMonoidHom_smul A τ)) := by
  rw [infl_def, NonabelianH1.map_mk]

/-- Inflation preserves the base point. -/
@[simp]
theorem infl_one (τ : L →ₐ[k] M) : infl A τ 1 = 1 := by
  rw [infl_def, NonabelianH1.map_one]

/-- An inflated class restricts to the base point on the subgroup of `Gal(M/k)` that fixes the image
of `L`. For the converse, see `mem_range_infl_iff`. -/
@[simp]
theorem res_infl (τ : L →ₐ[k] M) (c : NonabelianH1 Gal(L/k) (GaloisPoints k A L)) :
    NonabelianH1.res τ.fieldRange.fixingSubgroup (infl A τ c) = 1 := by
  rw [infl_def, ← τ.ker_restrictNormalHom, ← τ.toMonoidHom_restrictNormalContinuousMonoidHom]
  exact NonabelianH1.res_ker_map _ c

/-- **The inflation map does not depend on the embedding** `L → M`. -/
theorem infl_embedding_independent (τ τ' : L →ₐ[k] M) : infl A τ = infl A τ' := by
  obtain ⟨s, rfl⟩ := τ'.exists_comp_eq_of_normal τ
  rw [infl_def, infl_def]
  refine NonabelianH1.map_eq_map_of_conj _ _ s (fun g ↦ ?_) fun x ↦ ?_
  · simp only [AlgHom.coe_restrictNormalContinuousMonoidHom, τ'.restrictNormalHom_comp]
  · rw [mapValue_comp, ContinuousMonoidHom.comp_toFun, mapValue_algEquiv]

variable (k A L) in
/-- Inflation along the identity is the identity. -/
@[simp]
theorem infl_id : infl A (.id k L) = id := by
  rw [infl_def]
  refine Eq.trans ?_ NonabelianH1.map_id
  refine NonabelianH1.map_eq_map_of_conj _ _ 1 (fun g ↦ ?_) fun x ↦ by simp
  rw [AlgHom.coe_restrictNormalContinuousMonoidHom, AlgHom.restrictNormalHom_eq_iff]
  simp

/-- Inflation along a composite of embeddings is the composite of the inflation maps. -/
theorem infl_comp {N : Type*} [Field N] [Algebra k N] [Normal k M] (υ : M →ₐ[k] N) (τ : L →ₐ[k] M)
    (c : NonabelianH1 Gal(L/k) (GaloisPoints k A L)) :
    infl A (υ.comp τ) c = infl A υ (infl A τ c) := by
  rw [infl_def, infl_def, infl_def,
    NonabelianH1.map_map τ.restrictNormalContinuousMonoidHom (mapValue A τ)
    (mapValue_restrictNormalContinuousMonoidHom_smul A τ) υ.restrictNormalContinuousMonoidHom
    (mapValue A υ) (mapValue_restrictNormalContinuousMonoidHom_smul A υ)]
  exact congrFun (NonabelianH1.map_eq_map_of_conj _ _ 1 (fun g ↦ by simp)
    fun x ↦ by simp [mapValue_comp]) c

/-- Inflation is natural in the affine group. -/
theorem map_infl {B : Type*} [Semiring B] [_root_.HopfAlgebra k B] (φ : A →ₐc[k] B) (τ : L →ₐ[k] M)
    (c : NonabelianH1 Gal(L/k) (GaloisPoints k B L)) :
    NonabelianH1.map (.id _) (map M φ) (fun σ x ↦ map_smul φ σ x) (infl B τ c) =
      infl A τ (NonabelianH1.map (.id _) (map L φ) (fun σ x ↦ map_smul φ σ x) c) := by
  rw [infl_def, infl_def, NonabelianH1.map_map τ.restrictNormalContinuousMonoidHom (mapValue B τ)
    (mapValue_restrictNormalContinuousMonoidHom_smul B τ) (.id _) (map M φ)
    (fun σ x ↦ map_smul φ σ x),
    NonabelianH1.map_map (.id _) (map L φ) (fun σ x ↦ map_smul φ σ x)
      τ.restrictNormalContinuousMonoidHom (mapValue A τ)
      (mapValue_restrictNormalContinuousMonoidHom_smul A τ)]
  exact congrFun (NonabelianH1.map_eq_map_of_conj _ _ 1 (fun g ↦ by simp)
    fun x ↦ by simp) c

section Commutative

variable [Coalgebra.IsCocomm k A]

variable (A) in
/-- The inflation map for a commutative affine group `G`, as a homomorphism of groups. -/
noncomputable def inflHom (τ : L →ₐ[k] M) :
    NonabelianH1 Gal(L/k) (GaloisPoints k A L) →* NonabelianH1 Gal(M/k) (GaloisPoints k A M) :=
  NonabelianH1.mapHom τ.restrictNormalContinuousMonoidHom (mapValue A τ)
    (mapValue_restrictNormalContinuousMonoidHom_smul A τ)

@[simp]
theorem inflHom_apply (τ : L →ₐ[k] M) (c : NonabelianH1 Gal(L/k) (GaloisPoints k A L)) :
    inflHom A τ c = infl A τ c := by
  rw [infl_def, inflHom, NonabelianH1.mapHom_apply]

end Commutative

end Inflation

section Descent

private theorem mem_range_mapValue_of_forall_smul_eq (τ : L →ₐ[k] M) [IsGalois τ.fieldRange M]
    (x : GaloisPoints k A M) (h : ∀ g, τ.restrictNormalContinuousMonoidHom g = 1 → g • x = x) :
    x ∈ Set.range (mapValue A τ) :=
  (mem_range_mapValue_iff τ).2 fun g hg ↦ h g <| by
    rwa [τ.coe_restrictNormalContinuousMonoidHom, ← MonoidHom.mem_ker, τ.ker_restrictNormalHom]

variable [Normal k M]

variable (A) in
/-- **Inflation is injective.** Let `M/k` be normal and `M` Galois over the image of `L`. The class
of a cocycle of `Gal(L/k)` is determined by its inflation to `M`. -/
theorem infl_injective (τ : L →ₐ[k] M) [IsGalois τ.fieldRange M] :
    Function.Injective (infl A τ) :=
  infl_def (A := A) τ ▸ NonabelianH1.map_injective_of_surjective _
    τ.restrictNormalContinuousMonoidHom_surjective
    (mapValue_injective τ.injective) (mem_range_mapValue_of_forall_smul_eq τ)

/-- A class is inflated to the base point exactly when it is the base point. -/
@[simp]
theorem infl_eq_one_iff (τ : L →ₐ[k] M) [IsGalois τ.fieldRange M]
    {c : NonabelianH1 Gal(L/k) (GaloisPoints k A L)} : infl A τ c = 1 ↔ c = 1 :=
  (infl_injective A τ).eq_iff' (infl_one τ)

section ContinuousSMul

variable [ContinuousSMul Gal(M/k) (GaloisPoints k A M)]

/-- **Inflation–restriction.** Let `M/k` be normal and `M` Galois over the image of `L`, and suppose
that `Gal(M/k)` acts continuously on the discrete group `G(M)`, for instance that `G` is of finite
type. A class in `H¹(Gal(M/k), G(M))` is inflated from `L` exactly when its restriction to the
subgroup of `Gal(M/k)` that fixes the image of `L` is trivial. -/
theorem mem_range_infl_iff (τ : L →ₐ[k] M) [IsGalois τ.fieldRange M]
    {c : NonabelianH1 Gal(M/k) (GaloisPoints k A M)} :
    c ∈ Set.range (infl A τ) ↔ NonabelianH1.res τ.fieldRange.fixingSubgroup c = 1 := by
  rw [infl_def, ← τ.ker_restrictNormalHom, ← τ.toMonoidHom_restrictNormalContinuousMonoidHom]
  exact NonabelianH1.mem_range_map_iff_res_ker_eq_one _
    τ.isQuotientMap_restrictNormalContinuousMonoidHom
    (isEmbedding_mapValue τ.injective) (mem_range_mapValue_of_forall_smul_eq τ)

/-- **Inflation is bijective if `G` has no cohomology over `L`.** Let `L ⊆ M` be normal extensions
of `k` with `M/L` Galois, such that `H¹(Gal(M/L), G_L(M))` is trivial. Suppose that `Gal(M/k)` acts
continuously on the discrete group `G(M)`, for instance that `G` is of finite type. Then the
inflation map `H¹(Gal(L/k), G(L)) → H¹(Gal(M/k), G(M))` is bijective. -/
theorem infl_bijective [Algebra L M] [IsScalarTower k L M] [IsGalois L M]
    [Subsingleton (NonabelianH1 Gal(M/L) (GaloisPoints L (L ⊗[k] A) M))] :
    Function.Bijective (infl A (IsScalarTower.toAlgHom k L M)) := by
  let τ := IsScalarTower.toAlgHom k L M
  have : IsGalois τ.fieldRange M := IsGalois.fieldRange_toAlgHom_iff.2 inferInstance
  refine ⟨infl_injective A τ, fun c ↦ (mem_range_infl_iff τ).2 ?_⟩
  induction c using NonabelianH1.induction_on with | mk f =>
  -- The restriction of `f` to `Gal(M/L)`, as a cocycle with values in `G_L(M)`, is a coboundary.
  let ρ : Gal(M/L) →ₜ* Gal(M/k) :=
    ⟨AlgEquiv.restrictScalarsHom k, AlgEquiv.continuous_restrictScalarsHom k L M⟩
  have hρg (g : Gal(M/L)) : ρ g = AlgEquiv.restrictScalars k g :=
    AlgEquiv.restrictScalarsHom_apply k g
  have hρ (g : Gal(M/L)) (x : GaloisPoints k A M) :
      GaloisPoints.baseChange L A (.id k M) (ρ g • x) =
        g • GaloisPoints.baseChange L A (.id k M) x :=
    baseChange_smul L (fun _ ↦ by simp [hρg]) x
  obtain ⟨b, hb⟩ := NonabelianH1.mk_eq_one_iff.1 (Subsingleton.elim
    (NonabelianH1.mk (f.map ρ (GaloisPoints.baseChange L A (.id k M)) hρ)) 1)
  obtain ⟨b, rfl⟩ := (baseChange_id_bijective k L A M).surjective b
  rw [NonabelianH1.res_mk, NonabelianH1.mk_eq_one_iff]
  refine ⟨b, fun ⟨g, hg⟩ ↦ (baseChange_id_bijective k L A M).injective ?_⟩
  rw [← embeddingSubgroup_def, ← range_restrictScalarsHom_eq_embeddingSubgroup] at hg
  obtain ⟨g, rfl⟩ := hg
  simpa [← hρ, hρg] using hb g

end ContinuousSMul

end Descent

section FiniteLevel

variable [IsGalois k M]

omit [Normal k L] in
/-- **Every class is inflated from a finite Galois extension.** Let `M/k` be Galois. Every class in
`H¹(Gal(M/k), G(M))` is inflated from a finite Galois extension of `k` in `M`. The group `G` need
not be of finite type, because a continuous cocycle with discrete values is trivial on an open
subgroup. -/
theorem exists_mem_range_infl_val (c : NonabelianH1 Gal(M/k) (GaloisPoints k A M)) :
    ∃ F : FiniteGaloisIntermediateField k M, c ∈ Set.range (infl A F.val) := by
  induction c using NonabelianH1.induction_on with | mk f =>
  obtain ⟨F, hF⟩ := exists_ker_restrictNormalHom_subset
    (((isOpen_discrete {1}).preimage f.continuous).mem_nhds f.apply_one)
  obtain ⟨e, he⟩ := NonabelianH1.Cocycle.exists_map_eq
    (mapValue_restrictNormalContinuousMonoidHom_smul A F.val)
    F.val.isQuotientMap_restrictNormalContinuousMonoidHom
    (isEmbedding_mapValue F.val.injective) (mem_range_mapValue_of_forall_smul_eq F.val) (f := f)
    fun g hg ↦ hF (by simpa using hg)
  exact ⟨F, .mk e, by rw [infl_mk, he]⟩

omit [Normal k L] in
/-- **Vanishing of `H¹` can be checked at finite level.** Let `M/k` be Galois and `G` an affine
group over `k`. If `H¹(Gal(F/k), G(F))` is trivial for every finite Galois extension `F/k` in `M`,
then the continuous cohomology `H¹(Gal(M/k), G(M))` is trivial. -/
theorem subsingleton_nonabelianH1_of_forall_finiteGaloisIntermediateField
    (h : ∀ F : FiniteGaloisIntermediateField k M,
      Subsingleton (NonabelianH1 Gal(F/k) (GaloisPoints k A F))) :
    Subsingleton (NonabelianH1 Gal(M/k) (GaloisPoints k A M)) :=
  subsingleton_of_forall_eq 1 fun c ↦ by
    obtain ⟨F, d, rfl⟩ := exists_mem_range_infl_val c
    rw [Subsingleton.elim d 1, infl_one]

end FiniteLevel

end TauCeti.GaloisPoints
