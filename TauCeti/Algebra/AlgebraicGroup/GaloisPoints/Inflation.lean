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
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Conjugation

/-!
# Inflation in the Galois cohomology of an affine group

Let `G` be an affine group over a field `k`, with coordinate Hopf algebra `A`, and let `τ : L → M`
be an embedding of normal extensions of `k`. The restriction `Gal(M/k) → Gal(L/k)` along `τ` and the
map `G(L) → G(M)` induce the **inflation map**

`H¹(Gal(L/k), G(L)) → H¹(Gal(M/k), G(M))`

in continuous nonabelian cohomology. It does not depend on `τ`. If `M/k` is a Galois extension, then
inflation is injective, and its image consists of the classes that become trivial on the subgroup of
`Gal(M/k)` that fixes `L`. If moreover `H¹(Gal(M/L), G_L(M))` is trivial, then inflation is
bijective: the cohomology of `G` over `k` can be computed with the smaller extension `L`.

Suppose that `G` is of finite type. A cocycle of `Gal(M/k)` is trivial on an open subgroup, so every
class is inflated from a finite Galois extension of `k` in `M`. Hence `H¹(Gal(M/k), G(M))` is
trivial if every cocycle of every finite Galois extension of `k` is a coboundary.

## Main definitions

* `TauCeti.GaloisPoints.infl`: the inflation map along an embedding `L → M`.
* `TauCeti.GaloisPoints.inflHom`: the inflation map as a homomorphism, for commutative `G`.

## Main results

* `TauCeti.GaloisPoints.infl_eq`: the inflation map does not depend on the embedding.
* `TauCeti.GaloisPoints.infl_id` and `TauCeti.GaloisPoints.infl_comp`: the identity and composition
  laws.
* `TauCeti.GaloisPoints.map_infl`: the inflation map is natural in `G`.
* `TauCeti.GaloisPoints.infl_injective`: the inflation map is injective.
* `TauCeti.GaloisPoints.mem_range_infl_iff`: the image of the inflation map.
* `TauCeti.GaloisPoints.infl_bijective`: the inflation map is bijective if `H¹(Gal(M/L), G_L(M))` is
  trivial.
* `TauCeti.GaloisPoints.exists_mem_range_infl_val`: every class is inflated from a finite Galois
  extension.
* `TauCeti.GaloisPoints.subsingleton_nonabelianH1`: vanishing of `H¹` can be checked on finite
  Galois extensions.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8 and II.1.
-/

public section

open TensorProduct

namespace TauCeti.GaloisPoints

variable {k : Type*} {A : Type*} {L M : Type*} [Field k] [Semiring A] [_root_.HopfAlgebra k A]
  [Field L] [Algebra k L] [Field M] [Algebra k M]

section Normal

variable [Normal k L] [Normal k M]

/-- Restriction of automorphisms along an embedding, as a continuous homomorphism. -/
private noncomputable def restrictHom (τ : L →ₐ[k] M) : Gal(M/k) →ₜ* Gal(L/k) :=
  ⟨τ.restrictNormalHom, τ.isQuotientMap_restrictNormalHom.continuous⟩

private theorem apply_restrictHom (τ : L →ₐ[k] M) (g : Gal(M/k)) (x : L) :
    τ (restrictHom τ g x) = g (τ x) :=
  τ.restrictNormalHom_commutes g x

variable (A) in
private theorem mapValue_restrictHom_smul (τ : L →ₐ[k] M) (g : Gal(M/k)) (x : GaloisPoints k A L) :
    mapValue A τ (restrictHom τ g • x) = g • mapValue A τ x :=
  mapValue_smul (apply_restrictHom τ g) x

variable (A) in
/-- **Inflation** `H¹(Gal(L/k), G(L)) → H¹(Gal(M/k), G(M))` for the affine group `G = Spec A`, along
an embedding `τ : L → M` of normal extensions of `k`. By `infl_eq` it does not depend on `τ`. -/
noncomputable def infl (τ : L →ₐ[k] M) :
    NonabelianH1 Gal(L/k) (GaloisPoints k A L) → NonabelianH1 Gal(M/k) (GaloisPoints k A M) :=
  NonabelianH1.map (restrictHom τ) (mapValue A τ) (mapValue_restrictHom_smul A τ)

/-- The inflation of the class of a cocycle `c` is the class of a cocycle `c'` if `c'` is the
composite of the restriction to `L`, of `c`, and of the inclusion `G(L) → G(M)`. -/
theorem infl_mk_eq_mk (τ : L →ₐ[k] M) {c : NonabelianH1.Cocycle Gal(L/k) (GaloisPoints k A L)}
    {c' : NonabelianH1.Cocycle Gal(M/k) (GaloisPoints k A M)}
    (h : ∀ g, c' g = mapValue A τ (c (τ.restrictNormalHom g))) :
    infl A τ (.mk c) = .mk c' :=
  (NonabelianH1.map_mk _ _ _ c).trans <| congrArg _ <| NonabelianH1.Cocycle.ext fun g ↦
    (NonabelianH1.Cocycle.map_apply ..).trans (h g).symm

/-- Inflation preserves the base point. -/
@[simp]
theorem infl_one (τ : L →ₐ[k] M) : infl A τ 1 = 1 :=
  NonabelianH1.map_one _ _ _

/-- **The inflation map does not depend on the embedding** `L → M`. -/
theorem infl_eq (τ τ' : L →ₐ[k] M) : infl A τ = infl A τ' := by
  obtain ⟨s, rfl⟩ := τ'.exists_comp_eq_of_normal τ
  refine NonabelianH1.map_eq_map_of_conj _ _ s (fun g ↦ ?_) fun x ↦ ?_
  · refine (AlgHom.restrictNormalHom_eq_iff _).2 fun x ↦ ?_
    simp [apply_restrictHom]
  · rw [mapValue_comp, ContinuousMonoidHom.comp_toFun, mapValue_algEquiv]

variable (k A L) in
/-- Inflation along the identity is the identity. -/
@[simp]
theorem infl_id : infl A (.id k L) = id := by
  refine Eq.trans ?_ NonabelianH1.map_id
  refine NonabelianH1.map_eq_map_of_conj _ _ 1 (fun g ↦ ?_) fun x ↦ by simp
  exact (AlgHom.restrictNormalHom_eq_iff _).2 fun x ↦ by simp

/-- Inflation along a composite of embeddings is the composite of the inflation maps. -/
theorem infl_comp {N : Type*} [Field N] [Algebra k N] [Normal k N] (υ : M →ₐ[k] N) (τ : L →ₐ[k] M)
    (c : NonabelianH1 Gal(L/k) (GaloisPoints k A L)) :
    infl A (υ.comp τ) c = infl A υ (infl A τ c) := by
  rw [infl, infl, infl, NonabelianH1.map_map (restrictHom τ) (mapValue A τ)
    (mapValue_restrictHom_smul A τ) (restrictHom υ) (mapValue A υ) (mapValue_restrictHom_smul A υ)]
  refine congrFun (NonabelianH1.map_eq_map_of_conj _ _ 1 (fun g ↦ ?_) fun x ↦ ?_) c
  · refine (AlgHom.restrictNormalHom_eq_iff _).2 fun x ↦ ?_
    simp [apply_restrictHom]
  · simp [mapValue_comp]

/-- Inflation is natural in the affine group. -/
theorem map_infl {B : Type*} [Semiring B] [_root_.HopfAlgebra k B] (φ : A →ₐc[k] B) (τ : L →ₐ[k] M)
    (c : NonabelianH1 Gal(L/k) (GaloisPoints k B L)) :
    NonabelianH1.map (.id _) (map M φ) (fun σ x ↦ map_smul φ σ x) (infl B τ c) =
      infl A τ (NonabelianH1.map (.id _) (map L φ) (fun σ x ↦ map_smul φ σ x) c) := by
  rw [infl, infl, NonabelianH1.map_map (restrictHom τ) (mapValue B τ)
    (mapValue_restrictHom_smul B τ) (.id _) (map M φ) (fun σ x ↦ map_smul φ σ x),
    NonabelianH1.map_map (.id _) (map L φ) (fun σ x ↦ map_smul φ σ x) (restrictHom τ)
      (mapValue A τ) (mapValue_restrictHom_smul A τ)]
  exact congrFun (NonabelianH1.map_eq_map_of_conj _ _ 1 (fun g ↦ by simp)
    fun x ↦ by simp [map_mapValue]) c

section Commutative

variable [Coalgebra.IsCocomm k A]

variable (A) in
/-- The inflation map for a commutative affine group `G`, as a homomorphism of groups. -/
noncomputable def inflHom (τ : L →ₐ[k] M) :
    NonabelianH1 Gal(L/k) (GaloisPoints k A L) →* NonabelianH1 Gal(M/k) (GaloisPoints k A M) :=
  NonabelianH1.mapHom (restrictHom τ) (mapValue A τ) (mapValue_restrictHom_smul A τ)

@[simp]
theorem inflHom_apply (τ : L →ₐ[k] M) (c : NonabelianH1 Gal(L/k) (GaloisPoints k A L)) :
    inflHom A τ c = infl A τ c :=
  NonabelianH1.mapHom_apply _ _ _ c

end Commutative

end Normal

section IsGalois

variable [Normal k L] [IsGalois k M]

private theorem mem_range_of_forall_restrictHom (τ : L →ₐ[k] M) (x : GaloisPoints k A M)
    (h : ∀ g, restrictHom τ g = 1 → g • x = x) : x ∈ Set.range (mapValue A τ) :=
  (mem_range_mapValue_iff τ).2 fun g hg ↦ h g <| MonoidHom.mem_ker.1 <|
    τ.ker_restrictNormalHom.ge hg

variable (A) in
/-- **Inflation is injective.** The class of a cocycle of `Gal(L/k)` is determined by its inflation
to a Galois extension `M/k`. -/
theorem infl_injective (τ : L →ₐ[k] M) : Function.Injective (infl A τ) :=
  NonabelianH1.map_injective_of_surjective _ τ.restrictNormalHom_surjective
    (mapValue_injective τ.injective) (mem_range_of_forall_restrictHom τ)

/-- A class is inflated to the base point exactly when it is the base point. -/
@[simp]
theorem infl_eq_one_iff (τ : L →ₐ[k] M) {c : NonabelianH1 Gal(L/k) (GaloisPoints k A L)} :
    infl A τ c = 1 ↔ c = 1 :=
  (infl_injective A τ).eq_iff' (infl_one τ)

variable [Algebra.FiniteType k A]

/-- **Inflation–restriction.** A class in `H¹(Gal(M/k), G(M))` is inflated from `L` exactly when its
restriction to the subgroup of `Gal(M/k)` that fixes the image of `L` is trivial. -/
theorem mem_range_infl_iff (τ : L →ₐ[k] M) {c : NonabelianH1 Gal(M/k) (GaloisPoints k A M)} :
    c ∈ Set.range (infl A τ) ↔ NonabelianH1.res τ.fieldRange.fixingSubgroup c = 1 := by
  rw [← τ.ker_restrictNormalHom]
  exact NonabelianH1.mem_range_map_iff_res_ker_eq_one _ τ.isQuotientMap_restrictNormalHom
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (mapValue_injective τ.injective) fun _ _ ↦ isClosed_discrete _).isEmbedding
    (mem_range_of_forall_restrictHom τ)

/-- **Inflation is bijective if `G` has no cohomology over `L`.** Let `L ⊆ M` be extensions of `k`,
with `L/k` normal and `M/k` Galois, such that `H¹(Gal(M/L), G_L(M))` is trivial. Then the inflation
map `H¹(Gal(L/k), G(L)) → H¹(Gal(M/k), G(M))` is bijective. -/
theorem infl_bijective [Algebra L M] [IsScalarTower k L M]
    [Subsingleton (NonabelianH1 Gal(M/L) (GaloisPoints L (L ⊗[k] A) M))] :
    Function.Bijective (infl A (IsScalarTower.toAlgHom k L M)) := by
  refine ⟨infl_injective A _, fun c ↦ (mem_range_infl_iff _).2 ?_⟩
  induction c using NonabelianH1.induction_on with | mk f =>
  -- The restriction of `f` to `Gal(M/L)`, as a cocycle with values in `G_L(M)`, is a coboundary.
  let ρ : Gal(M/L) →ₜ* Gal(M/k) :=
    ⟨AlgEquiv.restrictScalarsHom k, AlgEquiv.continuous_restrictScalarsHom k L M⟩
  have hρ (g : Gal(M/L)) (x : GaloisPoints k A M) :
      GaloisPoints.baseChange L A (.id k M) (ρ g • x) =
        g • GaloisPoints.baseChange L A (.id k M) x :=
    baseChange_smul L (fun _ ↦ rfl) x
  obtain ⟨b, hb⟩ := NonabelianH1.mk_eq_one_iff.1 (Subsingleton.elim
    (NonabelianH1.mk (f.map ρ (GaloisPoints.baseChange L A (.id k M)) hρ)) 1)
  obtain ⟨b, rfl⟩ := (baseChange_id_bijective k L A M).surjective b
  rw [NonabelianH1.res_mk, NonabelianH1.mk_eq_one_iff]
  refine ⟨b, fun ⟨g, hg⟩ ↦ (baseChange_id_bijective k L A M).injective ?_⟩
  rw [← AlgHom.ker_restrictNormalHom, AlgHom.restrictNormalHom_toAlgHom,
    ← AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom] at hg
  obtain ⟨g, rfl⟩ := hg
  have hρg : ρ g = AlgEquiv.restrictScalars k g := rfl
  simpa [← hρ, hρg] using hb g

/-- **Every class is inflated from a finite Galois extension**, for a group of finite type. -/
theorem exists_mem_range_infl_val (c : NonabelianH1 Gal(M/k) (GaloisPoints k A M)) :
    ∃ F : FiniteGaloisIntermediateField k M, c ∈ Set.range (infl A F.val) := by
  induction c using NonabelianH1.induction_on with | mk f =>
  obtain ⟨F, hF⟩ := exists_ker_restrictNormalHom_subset
    (((isOpen_discrete {1}).preimage f.continuous).mem_nhds f.apply_one)
  refine ⟨F, (mem_range_infl_iff _).2 ?_⟩
  rw [NonabelianH1.res_mk, NonabelianH1.mk_eq_one_iff]
  refine ⟨1, fun ⟨g, hg⟩ ↦ ?_⟩
  have : f g = 1 := hF (by simpa [IntermediateField.restrictNormalHom_ker] using hg)
  simp [this]

/-- **Vanishing of `H¹` can be checked at finite level.** Let `G` be an affine group of finite type
over `k`. If every cocycle of `Gal(F/k)` with values in `G(F)` is a coboundary for every finite
Galois extension `F/k` in `M`, then the continuous cohomology `H¹(Gal(M/k), G(M))` is trivial. -/
theorem subsingleton_nonabelianH1
    (h : ∀ F : FiniteGaloisIntermediateField k M,
      Subsingleton (NonabelianH1 Gal(F/k) (GaloisPoints k A F))) :
    Subsingleton (NonabelianH1 Gal(M/k) (GaloisPoints k A M)) :=
  subsingleton_of_forall_eq 1 fun c ↦ by
    obtain ⟨F, d, rfl⟩ := exists_mem_range_infl_val c
    rw [Subsingleton.elim d 1, infl_one]

end IsGalois
end TauCeti.GaloisPoints
