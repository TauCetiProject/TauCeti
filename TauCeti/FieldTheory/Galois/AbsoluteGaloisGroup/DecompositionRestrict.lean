/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.Abelian.Maximal
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# Restricting the abelianized absolute Galois group of an extension to a finite normal layer

Let `F/K` be a field extension, not necessarily algebraic, and `L/K` a finite normal extension.
Every `K`-embedding `j : L →ₐ[K] Fᵃˡᵍ` into an algebraic closure of `F` has a `G_F`-stable image,
because `L/K` is normal, so an automorphism `τ ∈ G_F = Gal(Fᵃˡᵍ/F)` induces the automorphism `σ` of
`L/K` with `j ∘ σ = τ ∘ j` (`AlgHom.restrictNormalHom`). The map `τ ↦ σ` depends on `j`, but two
embeddings differ by an automorphism of `L/K` and the two maps by conjugation by it
(`AlgHom.restrictNormalHom_comp`), which `Gal(L/K)^ab` does not see. The kernel is open, since `τ`
fixes `j(L)` once it fixes the images of a `K`-basis of `L`; so the map factors through the
topological abelianization `G_F^ab`, and gives a homomorphism

```text
decompositionRestrict K F L : G_F^ab →* Gal(L/K)^ab,   [τ] ↦ [σ]   whenever j ∘ σ = τ ∘ j,
```

for every `j` (`decompositionRestrict_mk`). When `K` is a number field and `F = K_v` a completion,
a `K`-embedding `j` of `L` into `K_vᵃˡᵍ` is a place of `L` above `v`, and the image of `G_{K_v}` in
`Gal(L/K)` is the decomposition group of that place. The absolute local Artin map of `K_v` takes
values in `G_{K_v}^ab`, so `decompositionRestrict` is the map that reads a local Artin symbol in
`Gal(L/K)^ab`, as the local–global compatibility of a global reciprocity map requires; the same
construction serves the finite and the infinite places.

The global theory works with the separable closure `Kˢ`, through the maps
`TauCeti.absoluteGaloisGroupMap τ : G_F → G_K` attached to embeddings `τ : Kˢ →ₐ[K] Fˢ`. Read along
any such `τ` and any embedding `iota` of `L` into `Kˢ`, `decompositionRestrict` is restriction to
`L` (`decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap`).
For `F = K`, the separable-closure representative rule is
`decompositionRestrict_mk_eq_restrictNormalHom_separableClosure`.

## Main definitions

* `TauCeti.decompositionRestrict K F L`: the homomorphism `G_F^ab →* Gal(L/K)^ab`.

## Main results

* `AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom`: restriction of
  `Gal(Ω/F)` to `Gal(L/K)` along an embedding of `L` into an extension `Ω` of `F` has
  open kernel.
* `TauCeti.decompositionRestrict_mk`: the class of `τ` goes to the class of the automorphism `σ`
  of `L` with `j ∘ σ = τ ∘ j`, for every `K`-embedding `j : L →ₐ[K] Fᵃˡᵍ`.
* `TauCeti.decompositionRestrict_surjective`: for `F = K`, the restriction is onto.
* `MonoidHom.finrank_eq_natCard_range_of_ker_eq_decompositionRestrict`: for `L/K` abelian, a
  homomorphism on `G_K^ab` with the kernel of the restriction has an image of order `[L : K]`.
* `OpenSubgroup.exists_ker_decompositionRestrict_eq`: every open subgroup of `G_K^ab` is the kernel
  of the restriction to a finite abelian extension of `K`.
* `TauCeti.decompositionRestrict_mk_eq_restrictNormalHom`: the value on the class of `τ`, as the
  class of the restriction of `τ` along a chosen `j`.
* `TauCeti.decompositionRestrict_mk_mapOfAlgebra`: the comparison with the homomorphism
  on absolute Galois groups defined using algebraic closures.
* `TauCeti.decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap`: the comparison
  with restriction along the separable closures.
* `TauCeti.decompositionRestrict_topologicalAbelianizationCongr_algAutCongr`:
  `decompositionRestrict` intertwines conjugation by compatible ring automorphisms on `G_K^ab`
  and on finite normal layers.
* `TauCeti.decompositionRestrict_comp`: compatibility with restriction to a normal subextension.
* `AlgHom.map_restrictNormalHom_map_restrictScalarsHom_decompositionRestrict`: compatibility
  with a change of base field `K ⊆ F` of the layer.
* `TauCeti.isOpen_ker_decompositionRestrict`: the restriction has open kernel.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §9 (decomposition groups and completions)
  and Chapter VI, §5 (local–global compatibility of the reciprocity map).
* J. S. Milne, *Class Field Theory*, Chapter V, §5, and Chapter VII, §5.
-/

public section

noncomputable section

namespace TauCeti

/-! ### Openness of the kernel of restriction -/

/-- Let `F/K` be an extension, `Ω` an extension of `F` and `K`, and `L/K` finite normal.
Restriction of `Gal(Ω/F)` to `Gal(L/K)` along a `K`-embedding `j : L →ₐ[K] Ω` has open kernel:
an automorphism of `Ω/F` fixing the images under `j` of a `K`-basis of `L` fixes `j(L)`, and those
images generate a finite extension of `F`. -/
theorem _root_.AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom
    {K F L Ω : Type*} [Field K] [Field F] [Field L] [Field Ω] [Algebra K F] [Algebra K L]
    [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [FiniteDimensional K L] [Normal K L] (j : L →ₐ[K] Ω) :
    IsOpen ((j.restrictNormalHom.comp
      (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K))).ker : Set Gal(Ω/F)) := by
  let b := Module.finBasis K L
  let E := IntermediateField.adjoin F (Set.range fun i ↦ j (b i))
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    fun _ ⟨i, hi⟩ ↦ by
      subst hi
      exact ((Algebra.IsIntegral.isIntegral (R := K) (b i)).map j).tower_top
  refine Subgroup.isOpen_mono (fun τ hτ ↦ ?_) E.fixingSubgroup_isOpen
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, AlgHom.restrictNormalHom_eq_iff]
  -- `τ ∘ j` and `j` are `K`-linear maps agreeing on the basis `b`.
  have h : ((AlgEquiv.restrictScalars K τ : Ω ≃ₐ[K] Ω) : Ω →ₐ[K] Ω).toLinearMap ∘ₗ
      j.toLinearMap = j.toLinearMap :=
    b.ext fun i ↦ hτ ⟨j (b i), IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  exact fun x ↦ (LinearMap.congr_fun h x).trans (by simp)

/-! ### The restriction map -/

variable (K F L : Type*) [Field K] [Field F] [Algebra K F] [Field L] [Algebra K L] [Normal K L]

variable {K F L} in
/-- Restriction of `G_F` to `Gal(L/K)` along `j : L →ₐ[K] Fᵃˡᵍ`, with source Mathlib's
`Field.absoluteGaloisGroup F`. That type carries its own group instance, which is not reducibly
the one of `Gal(Fᵃˡᵍ/F)`, so `AlgHom.restrictNormalHom_commutes` and
`AlgHom.restrictNormalHom_eq_iff` are restated below for this source; rewriting with the originals
would have to cross the two instances. -/
private def restrictAlong (j : L →ₐ[K] AlgebraicClosure F) :
    Field.absoluteGaloisGroup F →* Gal(L/K) :=
  j.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)

variable {K F L} in
/-- `restrictAlong j τ` is the automorphism of `L` intertwined with `τ` by `j`. -/
private theorem restrictAlong_commutes (j : L →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) (y : L) :
    j (restrictAlong j τ y) = τ.toRingEquiv (j y) :=
  j.restrictNormalHom_commutes _ y

variable {K F L} in
/-- `restrictAlong j τ` is the unique automorphism of `L` intertwined with `τ` by `j`. -/
private theorem restrictAlong_eq_iff (j : L →ₐ[K] AlgebraicClosure F)
    {τ : Field.absoluteGaloisGroup F} {σ : Gal(L/K)} :
    restrictAlong j τ = σ ↔ ∀ y, j (σ y) = τ.toRingEquiv (j y) :=
  ⟨fun h y ↦ h ▸ restrictAlong_commutes j τ y, fun h ↦ AlgEquiv.ext fun y ↦
    j.injective ((restrictAlong_commutes j τ y).trans (h y).symm)⟩

variable {K F L} in
/-- Precomposing `j` with an automorphism `ρ` of `L/K` conjugates `restrictAlong j` by `ρ`. -/
private theorem restrictAlong_comp (j : L →ₐ[K] AlgebraicClosure F) (ρ : Gal(L/K))
    (τ : Field.absoluteGaloisGroup F) :
    restrictAlong (j.comp (ρ : L →ₐ[K] L)) τ = ρ⁻¹ * restrictAlong j τ * ρ := by
  rw [restrictAlong_eq_iff]
  intro y
  simp [AlgEquiv.mul_apply, restrictAlong_commutes]

variable {K F L} in
/-- Restriction of `G_F` to `Gal(L/K)` along `j` has open kernel. -/
private theorem isOpen_ker_restrictAlong [FiniteDimensional K L]
    (j : L →ₐ[K] AlgebraicClosure F) :
    IsOpen ((restrictAlong j).ker : Set (Field.absoluteGaloisGroup F)) :=
  AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom j

/-- **Restriction of `G_F^ab` to a finite normal layer `L/K`**, for an extension `F/K`: the class
of `τ ∈ G_F` goes to the class of the automorphism `σ` of `L/K` with `j ∘ σ = τ ∘ j`, for any
`K`-embedding `j : L →ₐ[K] Fᵃˡᵍ` (`decompositionRestrict_mk`). The value does not depend on `j`.
For a completion `F = K_v` of a number field the image of `G_F` in `Gal(L/K)` is the decomposition
group of the place of `L` above `v` given by `j`. -/
def decompositionRestrict [FiniteDimensional K L] :
    Field.absoluteGaloisGroupAbelianization F →* Group.Abelianization Gal(L/K) :=
  -- With the discrete topology on `Gal(L/K)^ab`, the restriction is continuous because its
  -- kernel is open, so it factors through the topological abelianization.
  letI : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
  haveI : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
  (TopologicalAbelianization.lift
    ⟨Group.Abelianization.of.comp (restrictAlong IsAlgClosed.lift),
      (Group.Abelianization.of.comp (restrictAlong IsAlgClosed.lift)).continuous_of_isOpen_ker
        (Subgroup.isOpen_mono (fun τ hτ ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hτ, map_one])
          (isOpen_ker_restrictAlong IsAlgClosed.lift))⟩).toMonoidHom

variable {K F L} in
/-- `decompositionRestrict` on the class of `τ`, along the embedding used to define it. -/
private theorem decompositionRestrict_mk_lift [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K F L (τ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of (restrictAlong IsAlgClosed.lift τ) := by
  let : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
  have : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
  rw [decompositionRestrict]
  exact TopologicalAbelianization.lift_mk _ τ

variable {K F L} [FiniteDimensional K L]

/-- The restriction of `G_F^ab` to a finite normal layer `L/K` has open kernel. -/
theorem isOpen_ker_decompositionRestrict :
    IsOpen ((decompositionRestrict K F L).ker :
      Set (Field.absoluteGaloisGroupAbelianization F)) := by
  -- In `G_F` the preimage of the kernel contains the open kernel of the restriction along `j`.
  have h : (restrictAlong (K := K) (F := F) (L := L) IsAlgClosed.lift).ker ≤
      (decompositionRestrict K F L).ker.comap (QuotientGroup.mk' _) := fun τ hτ ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, MonoidHom.mem_ker,
      decompositionRestrict_mk_lift, MonoidHom.mem_ker.1 hτ, map_one]
  have ho := Subgroup.isOpen_mono h (isOpen_ker_restrictAlong IsAlgClosed.lift)
  rw [Subgroup.coe_comap, QuotientGroup.coe_mk'] at ho
  exact (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.mp ho

/-- **The characterizing equation of `decompositionRestrict`.** For every `K`-embedding
`j : L →ₐ[K] Fᵃˡᵍ`, the class of `τ ∈ G_F` goes to the class of the automorphism `σ` of `L/K` with
`j ∘ σ = τ ∘ j`. -/
theorem decompositionRestrict_mk (j : L →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) (σ : Gal(L/K)) (hσ : ∀ y : L, j (σ y) = τ.toRingEquiv (j y)) :
    decompositionRestrict K F L (τ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of σ := by
  -- Two embeddings differ by an automorphism `ρ`, and the restrictions by conjugation by `ρ`.
  obtain ⟨ρ, rfl⟩ := (IsAlgClosed.lift : L →ₐ[K] AlgebraicClosure F).exists_comp_eq_of_normal j
  rw [← (restrictAlong_eq_iff _).2 hσ, restrictAlong_comp]
  simp [decompositionRestrict_mk_lift]

variable (K L) in
/-- For `F = K`, the restriction `G_K^ab → Gal(L/K)^ab` to a finite normal layer is onto, because an
automorphism of `L/K` extends to the algebraic closure of `K`. -/
theorem decompositionRestrict_surjective : Function.Surjective (decompositionRestrict K K L) := by
  intro x
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  let j : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨τ, rfl⟩ := j.restrictNormalHom_surjective σ
  exact ⟨_, decompositionRestrict_mk j τ _ (j.restrictNormalHom_commutes τ)⟩

open scoped IsMulCommutative in
/-- **The degree of an abelian extension is the order of the image of a character.** Let `L/K` be a
finite abelian extension and `χ` a homomorphism on `G_K^ab` with the same kernel as the restriction
to `Gal(L/K)^ab`. Then `[L : K]` is the order of the image of `χ`. -/
theorem _root_.MonoidHom.finrank_eq_natCard_range_of_ker_eq_decompositionRestrict
    [Algebra.IsSeparable K L] [IsMulCommutative Gal(L/K)] {M : Type*} [Group M]
    (χ : Field.absoluteGaloisGroupAbelianization K →* M)
    (hχ : χ.ker = (decompositionRestrict K K L).ker) :
    Module.finrank K L = Nat.card χ.range := by
  have : IsGalois K L := ⟨⟩
  rw [← Subgroup.index_ker, hχ, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (decompositionRestrict_surjective K L), Subgroup.card_top,
    ← Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(L/K))).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- `decompositionRestrict` on the class of `τ`, computed along any `K`-embedding
`j : L →ₐ[K] Fᵃˡᵍ` as the class of the restriction of `τ` to `j(L)`. -/
theorem decompositionRestrict_mk_eq_restrictNormalHom (j : L →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K F L (τ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of (j.restrictNormalHom (AlgEquiv.restrictScalarsHom K τ)) :=
  decompositionRestrict_mk j τ _ (restrictAlong_commutes j τ)

open scoped IsMulCommutative in
/-- **Open subgroups of `G_K^ab` are kernels of restrictions.** An open subgroup `U` of `G_K^ab` is
the kernel of the restriction to a finite abelian extension of `K`, namely to the separable part of
the fixed field of the preimage of `U` in `G_K`. -/
theorem _root_.OpenSubgroup.exists_ker_decompositionRestrict_eq
    (U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K)) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L)
      (_ : IsAbelianGalois K L), (decompositionRestrict K K L).ker = U.toSubgroup := by
  -- The preimage `N` of `U` is an open subgroup that contains the closed commutator subgroup.
  let N : Subgroup Gal(AlgebraicClosure K/K) :=
    U.toSubgroup.comap
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)
  have hN : IsOpen (N : Set Gal(AlgebraicClosure K/K)) := U.isOpen.preimage continuous_quotient_mk'
  have hC : (commutator Gal(AlgebraicClosure K/K)).topologicalClosure ≤ N := fun τ hτ ↦
    Subgroup.mem_comap.2 <| (congrArg (· ∈ U.toSubgroup)
      ((QuotientGroup.eq_one_iff (G := Field.absoluteGaloisGroup K)
        (N := (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) τ).2 hτ)).mpr
      U.toSubgroup.one_mem
  let L := IntermediateField.fixedField N ⊓ separableClosure K (AlgebraicClosure K)
  have hfin : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_fixedField_inf_separableClosure_of_isOpen hN
  have := isAbelianGalois_fixedField_inf_separableClosure K (AlgebraicClosure K)
  have hab : IsAbelianGalois K L := .of_algHom <|
    IntermediateField.inclusion (inf_le_inf_right _ (IntermediateField.fixedField_le hC))
  have hfix : L.fixingSubgroup = N := by
    rw [IntermediateField.fixingSubgroup_inf_separableClosure,
      fixingSubgroup_fixedField (Subgroup.isClosed_of_isOpen N hN)]
  refine ⟨L, hfin, hab, Subgroup.ext fun x ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective x
  -- `Gal(L/K)` is commutative, so the class of `τ` is trivial if and only if `τ` fixes `L`.
  have hof : Function.Injective (Group.Abelianization.of (G := Gal(L/K))) :=
    (Group.Abelianization.equivOfComm (H := Gal(L/K))).injective
  have hτ : τ ∈ L.fixingSubgroup ↔ (τ : Field.absoluteGaloisGroupAbelianization K) ∈ U := by
    rw [hfix]
    exact Subgroup.mem_comap
  rw [MonoidHom.mem_ker, decompositionRestrict_mk_eq_restrictNormalHom L.val τ]
  refine ((map_eq_one_iff Group.Abelianization.of hof).trans
    (restrictAlong_eq_iff (σ := 1) L.val)).trans (Iff.trans ?_ hτ)
  exact ⟨fun h ↦ (IntermediateField.mem_fixingSubgroup_iff L τ).2 fun y hy ↦ (h ⟨y, hy⟩).symm,
    fun h y ↦ ((IntermediateField.mem_fixingSubgroup_iff L τ).1 h y y.property).symm⟩

/-- For `σ` in the absolute Galois group of the extension field `F`, restriction
to a finite normal layer `L/K` gives the same class whether we restrict directly
or first map `σ` to the absolute Galois group of `K`. -/
theorem decompositionRestrict_mk_mapOfAlgebra
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (σ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K K L
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ : Field.absoluteGaloisGroupAbelianization K) =
      decompositionRestrict K F L (σ : Field.absoluteGaloisGroupAbelianization F) := by
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure F)
  rw [decompositionRestrict_mk_eq_restrictNormalHom i]
  refine (decompositionRestrict_mk (j.comp i) σ _ fun x ↦ ?_).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictNormalHom_commutes]
  exact absoluteGaloisGroup_mapOfAlgebra_commutes K F σ (i x)


/-- On a finite normal extension `L/K` embedded in the separable closure, the restriction
of the class of `σ` is the class of the restriction of `σ` along `ι`. -/
theorem decompositionRestrict_mk_eq_restrictNormalHom_separableClosure
    (ι : L →ₐ[K] SeparableClosure K) (σ : Field.absoluteGaloisGroup K) :
    decompositionRestrict K K L (σ : Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ)) := by
  refine decompositionRestrict_mk ((separableClosure K (AlgebraicClosure K)).val.comp ι) σ _
    fun y ↦ ?_
  simp only [AlgHom.comp_apply, IntermediateField.coe_val, AlgHom.restrictNormalHom_commutes]
  exact coe_absoluteGaloisGroupRestrictEquiv_apply K σ (ι y)

/-- **Compatibility with restriction to a normal subextension.** For a `K`-embedding
`f : M →ₐ[K] L` of a finite normal extension `M/K`, restricting `G_F^ab` to `Gal(L/K)^ab` and then
to `Gal(M/K)^ab` along `f` is restricting `G_F^ab` to `Gal(M/K)^ab`. -/
theorem decompositionRestrict_comp {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
    [Normal K M] (f : M →ₐ[K] L) :
    (Group.Abelianization.map f.restrictNormalHom).comp (decompositionRestrict K F L) =
      decompositionRestrict K F M := by
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun τ ↦ ?_)
  let j : L →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  have hσ := restrictAlong_commutes j τ
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [decompositionRestrict_mk j τ _ hσ, Group.Abelianization.map_of,
    decompositionRestrict_mk (j.comp f) τ (f.restrictNormalHom (restrictAlong j τ)) fun y ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, f.restrictNormalHom_commutes, hσ]]

/-- **Change of base field of the layer.** For `K ⊆ F ⊆ E`, restricting `G_E^ab` to a finite
normal layer `N/F`, reading the result in `Gal(N/K)^ab` and restricting along `f : M →ₐ[K] N` to a
finite normal `M/K` is restricting `G_E^ab` to `Gal(M/K)^ab`. -/
theorem _root_.AlgHom.map_restrictNormalHom_map_restrictScalarsHom_decompositionRestrict
    {E : Type*} [Field E] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    {N : Type*} [Field N] [Algebra K N] [Algebra F N] [IsScalarTower K F N]
    [FiniteDimensional F N] [Normal F N]
    {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M] [Normal K M] (f : M →ₐ[K] N)
    (x : Field.absoluteGaloisGroupAbelianization E) :
    Group.Abelianization.map f.restrictNormalHom
        (Group.Abelianization.map (AlgEquiv.restrictScalarsHom K)
          (decompositionRestrict F E N x)) =
      decompositionRestrict K E M x := by
  have h : (Group.Abelianization.map f.restrictNormalHom).comp
      ((Group.Abelianization.map (AlgEquiv.restrictScalarsHom K)).comp
        (decompositionRestrict F E N)) = decompositionRestrict K E M := by
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun τ ↦ ?_)
    let j : N →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [decompositionRestrict_mk j τ _ (restrictAlong_commutes j τ), Group.Abelianization.map_of,
      Group.Abelianization.map_of]
    refine (decompositionRestrict_mk ((j.restrictScalars K).comp f) τ _ fun y ↦ ?_).symm
    simp [AlgHom.restrictNormalHom_commutes, restrictAlong_commutes]
  exact DFunLike.congr_fun h x

/-! ### Comparison with restriction along the separable closures -/

/-- **`decompositionRestrict` along the separable closures.** Let `iota : L →ₐ[K] Kˢ` embed `L`
in the separable closure of `K` and `τ : Kˢ →ₐ[K] Fˢ` be an embedding of separable closures. Then
the class of `σ ∈ G_F` goes to the class of the restriction to `L`, along `iota`, of the image of
`σ` under `absoluteGaloisGroupMap τ : G_F → G_K`. -/
theorem decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap
    (iota : L →ₐ[K] SeparableClosure K) (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (σ : Field.absoluteGaloisGroup F) :
    decompositionRestrict K F L (σ : Field.absoluteGaloisGroupAbelianization F) =
      Group.Abelianization.of (iota.restrictNormalHom
        (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv F σ))) := by
  refine decompositionRestrict_mk
    ((((separableClosure F (AlgebraicClosure F)).val.restrictScalars K).comp τ).comp iota) σ _
    fun y ↦ ?_
  simp only [AlgHom.comp_apply, AlgHom.restrictNormalHom_commutes,
    absoluteGaloisGroupMap_commutes, AlgHom.restrictScalars_apply]
  exact coe_absoluteGaloisGroupRestrictEquiv_apply F σ (τ (iota y))

/-! ### Compatibility with conjugation by ring automorphisms -/

/-- **`decompositionRestrict` intertwines conjugation on `G_K^ab` with conjugation on a finite
normal layer.** Given compatible ring automorphisms `σ` of `K` and `ρ` of `AlgebraicClosure K`,
and a compatible ring isomorphism `eL : L₀ ≃+* L` of finite normal extensions of `K`, restricting
after conjugating by `ρ` agrees with conjugating along `eL` after restricting. -/
theorem decompositionRestrict_topologicalAbelianizationCongr_algAutCongr
    {K : Type*} [Field K]
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    (L₀ L : Type*) [Field L₀] [Field L] [Algebra K L₀] [Algebra K L]
    [FiniteDimensional K L₀] [FiniteDimensional K L] [Normal K L₀] [Normal K L]
    (eL : L₀ ≃+* L) (heL : ∀ c : K, eL (algebraMap K L₀ c) = algebraMap K L (σ c))
    (z : Field.absoluteGaloisGroupAbelianization K) :
    decompositionRestrict K K L
        ((RingEquiv.algAutCongrContinuousMulEquiv σ ρ hρ).topologicalAbelianizationCongr z) =
      (RingEquiv.algAutCongr σ eL heL).abelianizationCongr (decompositionRestrict K K L₀ z) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  let j₀ : L₀ →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j : L →ₐ[K] AlgebraicClosure K :=
    { toRingHom := (ρ.toRingHom.comp j₀.toRingHom).comp eL.symm.toRingHom
      commutes' := fun c ↦ by
        simp [RingEquiv.symm_apply_algebraMap_of_compat heL, j₀.commutes, hρ] }
  have hj (x : L₀) : j (eL x) = ρ (j₀ x) := by simp [j]
  -- `Field.absoluteGaloisGroup K` is definitionally `Gal(AlgebraicClosure K/K)`; this
  -- identification is intended so `AlgHom.restrictNormalHom` and `RingEquiv.algAutCongr` apply.
  let g' : Gal(AlgebraicClosure K/K) := g
  let τ₀ : Gal(L₀/K) := j₀.restrictNormalHom g'
  have hτ₀ : ∀ y : L₀, j₀ (τ₀ y) = g'.toRingEquiv (j₀ y) := fun y ↦
    j₀.restrictNormalHom_commutes g' y
  have hL₀ : decompositionRestrict K K L₀ (g : Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of τ₀ :=
    decompositionRestrict_mk j₀ g τ₀ hτ₀
  have hL : decompositionRestrict K K L
      (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of (RingEquiv.algAutCongr σ eL heL τ₀) := by
    refine decompositionRestrict_mk j (RingEquiv.algAutCongr σ ρ hρ g')
      (RingEquiv.algAutCongr σ eL heL τ₀) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := eL.surjective y
    simp [RingEquiv.algAutCongr_apply, hj, hτ₀]
  have hmk : (RingEquiv.algAutCongrContinuousMulEquiv σ ρ hρ).topologicalAbelianizationCongr
        (g : Field.absoluteGaloisGroupAbelianization K) =
      (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) :=
    RingEquiv.topologicalAbelianizationCongr_algAutCongrContinuousMulEquiv_mk σ ρ hρ g'
  rw [hmk, hL, hL₀, Group.abelianizationCongr_of]

end TauCeti
