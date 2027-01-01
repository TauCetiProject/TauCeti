/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coset
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Abelian
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Degree

/-!
# The decomposition of type-1 modules by cosets of the root lattice

Let `U_k` be the specialized integral form of a Cartan datum with weight lattice `X`, over a field
`k` and at any `q ∈ kˣ`. The weight spaces of a type-1 module `M` are the spaces of vectors on which
the torus of `U_k` acts by a weight, and `M` is their sum. Hence `M` is the direct sum of the
submodules `M_c`, for `c` in the quotient of `X` by the root lattice, where `M_c` is the sum of the
weight spaces `M_μ` with `μ` in the coset `c`. A `U_k`-linear map carries `M_c` into `M'_c`, and
there are no nonzero morphisms between type-1 modules with weights in different cosets.

More generally, this holds for the submodules `toralDegreeSubmodule k M f hf t`, where `f` is a
homomorphism from `X` to an abelian group that vanishes on the simple roots. The submodule `M_c` is
the case `f = D.rootCoset`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.HasWeightsIn`: the property of an object of
  `Rep_q(G)` that all its weights lie in a given set.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.isInternal_toralDegreeSubmodule` and
  `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.isInternal_rootCoset`: the direct sum decomposition
  of a type-1 module by a degree that vanishes on the simple roots, and by the cosets of the root
  lattice.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.HasWeightsIn.hom_eq_zero` and
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.hom_eq_zero_of_rootCoset_ne`: the vanishing
  of morphisms.

The modules with weights in a set `S` are closed under subobjects, quotients and finite products.
These are instances for `HasWeightsIn S`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

section Module

variable {ι X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X}

/-- The elements of `M_t` are those whose components of degree different from `t` vanish. -/
theorem SatisfiesWeightLaws.mem_toralDegreeSubmodule_iff (h : SatisfiesWeightLaws D M G.piece)
    {f : X →+ T} (hf : ∀ i, f (D.root i) = 0) {t : T} {m : M} :
    m ∈ toralDegreeSubmodule k M f hf t ↔
      ∀ μ, f μ ≠ t → (DirectSum.decompose G.piece m μ : M) = 0 := by
  rw [mem_toralDegreeSubmodule, ← h.piece_eq_toralWeightSpace]
  exact mem_coarsenGrading_iff G.piece f

/-- **A type-1 module is the direct sum of the submodules `M_t`**, for a degree `f` that vanishes on
the simple roots. -/
theorem IsTypeOne.isInternal_toralDegreeSubmodule [DecidableEq T] (h : IsTypeOne D k M)
    {f : X →+ T} (hf : ∀ i, f (D.root i) = 0) :
    DirectSum.IsInternal (toralDegreeSubmodule k M f hf) :=
  TauCeti.QuantizedEnvelopingAlgebra.isInternal_toralDegreeSubmodule hf
    h.iSup_toralWeightSpace_eq_top

/-- **A type-1 module is the direct sum of the submodules `M_c`**, over the cosets `c` of the root
lattice. -/
theorem IsTypeOne.isInternal_rootCoset
    [DecidableEq (X ⧸ Submodule.span ℤ (Set.range D.root))] (h : IsTypeOne D k M) :
    DirectSum.IsInternal (toralDegreeSubmodule k M D.rootCoset D.rootCoset_root) :=
  h.isInternal_toralDegreeSubmodule D.rootCoset_root

end Module

namespace TypeOneModuleCat

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type u} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {S S' : Set X} {M N : TypeOneModuleCat D k}

/-- All the weights of a type-1 module lie in the set `S`. -/
def HasWeightsIn (S : Set X) : ObjectProperty (TypeOneModuleCat D k) :=
  fun M => ∀ μ, toralWeightSpace D k M.obj μ ≠ ⊥ → μ ∈ S

theorem hasWeightsIn_iff :
    HasWeightsIn S M ↔ ∀ μ, toralWeightSpace D k M.obj μ ≠ ⊥ → μ ∈ S :=
  Iff.rfl

/-- The weights of a module can be computed in any grading satisfying the weight laws. -/
theorem hasWeightsIn_iff_of_satisfiesWeightLaws {G : InternalGrading k M.obj X}
    (hG : SatisfiesWeightLaws D M.obj G.piece) :
    HasWeightsIn S M ↔ ∀ μ, G.piece μ ≠ ⊥ → μ ∈ S := by
  rw [hasWeightsIn_iff, hG.piece_eq_toralWeightSpace]

theorem hasWeightsIn_mono (h : S ⊆ S') :
    HasWeightsIn S ≤ (HasWeightsIn S' : ObjectProperty (TypeOneModuleCat D k)) :=
  fun _ hM μ hμ => h (hM μ hμ)

/-- The weights of a submodule are weights of the module. -/
theorem HasWeightsIn.of_injective (hN : HasWeightsIn S N) (g : M ⟶ N)
    (hg : Function.Injective g.hom.hom.hom) : HasWeightsIn S M :=
  fun μ hμ => hN μ fun h => hμ (g.hom.hom.hom.toralWeightSpace_eq_bot_of_injective hg h)

/-- The weights of a quotient are weights of the module. -/
theorem HasWeightsIn.of_surjective (hM : HasWeightsIn S M) (g : M ⟶ N)
    (hg : Function.Surjective g.hom.hom.hom) : HasWeightsIn S N :=
  fun μ hμ => hM μ fun h => hμ <| by
    rw [← LinearMap.map_toralWeightSpace_of_surjective M.property.iSup_toralWeightSpace_eq_top _ hg,
      h, Submodule.map_bot]

/-- The modules with weights in `S` are closed under subobjects. -/
instance : (HasWeightsIn S : ObjectProperty (TypeOneModuleCat D k)).IsClosedUnderSubobjects where
  prop_of_mono g _ hN := hN.of_injective g ((mono_iff_injective g).mp inferInstance)

/-- The modules with weights in `S` are closed under quotients. -/
instance : (HasWeightsIn S : ObjectProperty (TypeOneModuleCat D k)).IsClosedUnderQuotients where
  prop_of_epi g _ hM := hM.of_surjective g ((epi_iff_surjective g).mp inferInstance)

/-- The zero module has no weights. -/
instance : (HasWeightsIn S : ObjectProperty (TypeOneModuleCat D k)).ContainsZero where
  exists_zero :=
    ⟨⟨FiniteHopfModuleCat.of PUnit, IsTypeOne.of_subsingleton⟩,
      IsZero.of_full_of_faithful_of_isZero (FiniteHopfModuleCat.isTypeOne D k).ι _ <| by
        rw [ObjectProperty.ι_obj]
        exact FiniteHopfModuleCat.isZero_of_subsingleton (FiniteHopfModuleCat.of PUnit),
      fun _ hμ => (hμ ((Submodule.eq_bot_iff _).mpr fun _ _ => Subsingleton.elim _ _)).elim⟩

/-- The weights of a product of two modules are weights of one of them. -/
instance : (HasWeightsIn S : ObjectProperty (TypeOneModuleCat D k)).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN μ hμ => by
    by_contra hS
    refine hμ ((Submodule.eq_bot_iff _).mpr fun m hm => ?_)
    have h₁ : (biprod.fst : M ⊞ N ⟶ M).hom.hom.hom m = 0 := (Submodule.mem_bot k).mp
      (not_not.mp (mt (hM μ) hS) ▸ LinearMap.map_mem_toralWeightSpace _ hm)
    have h₂ : (biprod.snd : M ⊞ N ⟶ N).hom.hom.hom m = 0 := (Submodule.mem_bot k).mp
      (not_not.mp (mt (hN μ) hS) ▸ LinearMap.map_mem_toralWeightSpace _ hm)
    -- Evaluate the underlying linear maps of `biprod.total` at `m`.
    have h := congrArg (fun g => (((FiniteHopfModuleCat.isTypeOne D k).ι ⋙
      FiniteHopfModuleCat.toHopfModuleCat k _).map g).hom m) (biprod.total (X := M) (Y := N))
    simp only [Functor.map_add, Functor.map_comp, HopfModuleCat.hom_add, HopfModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply] at h
    simp only [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.id_hom,
      FiniteHopfModuleCat.hom_hom_id, LinearMap.id_apply] at h
    rw [← h, h₁, h₂, map_zero, map_zero, add_zero]

/-- The modules with weights in `S` are closed under finite products. -/
instance : (HasWeightsIn S : ObjectProperty (TypeOneModuleCat D k)).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The weights of `M` have degree `t` exactly when `M = M_t`. -/
theorem hasWeightsIn_preimage_singleton_iff {T : Type*} [AddCommGroup T] {f : X →+ T}
    (hf : ∀ i, f (D.root i) = 0) {t : T} :
    HasWeightsIn (f ⁻¹' {t}) M ↔ toralDegreeSubmodule k M.obj f hf t = ⊤ :=
  (toralDegreeSubmodule_eq_top_iff hf M.property.iSup_toralWeightSpace_eq_top).symm

/-- **There are no nonzero morphisms between type-1 modules whose weights lie in disjoint sets.** -/
theorem HasWeightsIn.hom_eq_zero (hM : HasWeightsIn S M) (hN : HasWeightsIn S' N)
    (hS : Disjoint S S') (g : M ⟶ N) : g = 0 := by
  refine ((FiniteHopfModuleCat.isTypeOne D k).ι ⋙
    FiniteHopfModuleCat.toHopfModuleCat k _).map_injective (HopfModuleCat.hom_ext ?_)
  rw [Functor.map_zero, ModuleCat.hom_zero, Functor.comp_map, ObjectProperty.ι_map,
    ObjectProperty.ι_map]
  exact g.hom.hom.hom.eq_zero_of_toralWeightSpace_eq_bot M.property.iSup_toralWeightSpace_eq_top
    fun μ hμ => by_contra fun hμ' => Set.disjoint_left.mp hS (hM μ hμ) (hN μ hμ')

/-- **There are no nonzero morphisms between type-1 modules with weights in different cosets of the
root lattice.** -/
theorem hom_eq_zero_of_rootCoset_ne {c c' : X ⧸ Submodule.span ℤ (Set.range D.root)} (hc : c ≠ c')
    (hM : HasWeightsIn (D.rootCoset ⁻¹' {c}) M) (hN : HasWeightsIn (D.rootCoset ⁻¹' {c'}) N)
    (g : M ⟶ N) : g = 0 :=
  hM.hom_eq_zero hN ((Set.disjoint_singleton.mpr hc).preimage _) g

end TypeOneModuleCat

end TauCeti.QuantizedEnvelopingAlgebra
