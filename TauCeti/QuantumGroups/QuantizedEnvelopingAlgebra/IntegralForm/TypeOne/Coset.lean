/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RootCoset
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Category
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

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.piece_eq_toralWeightSpace`: the pieces of
  the grading of a type-1 module are its toral weight spaces.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.isInternal_toralDegreeSubmodule` and
  `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.isInternal_rootCoset`: the direct sum decomposition
  of a type-1 module by a degree that vanishes on the simple roots, and by the cosets of the root
  lattice.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.HasWeightsIn.hom_eq_zero` and
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.hom_eq_zero_of_rootCoset_ne`: the vanishing
  of morphisms.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open CategoryTheory LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

section Module

variable {ι X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X}

/-- The pieces of the grading of a type-1 module are its toral weight spaces. -/
theorem SatisfiesWeightLaws.piece_eq_toralWeightSpace (h : SatisfiesWeightLaws D M G.piece) :
    G.piece = toralWeightSpace D k M := by
  refine funext fun μ => le_antisymm (fun m hm => ?_) fun m hm =>
    h.mem_piece_iff.mpr (mem_toralWeightSpace.mp hm).2
  refine mem_toralWeightSpace.mpr ⟨fun y => ?_, h.toralBinomial_smul hm⟩
  rw [h.k_smul hm, algebraMap_T_eq_laurentParameter_zpow]

/-- A type-1 module is the sum of its toral weight spaces. -/
theorem IsTypeOne.iSup_toralWeightSpace (h : IsTypeOne D k M) :
    ⨆ μ, toralWeightSpace D k M μ = ⊤ := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.mp h
  rw [← hG.piece_eq_toralWeightSpace]
  exact G.isInternal.submodule_iSup_eq_top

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
  TauCeti.QuantizedEnvelopingAlgebra.isInternal_toralDegreeSubmodule hf h.iSup_toralWeightSpace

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

/-- The weights of `M` have degree `t` exactly when `M = M_t`. -/
theorem hasWeightsIn_preimage_singleton_iff {T : Type*} [AddCommGroup T] {f : X →+ T}
    (hf : ∀ i, f (D.root i) = 0) {t : T} :
    HasWeightsIn (f ⁻¹' {t}) M ↔ toralDegreeSubmodule k M.obj f hf t = ⊤ :=
  (toralDegreeSubmodule_eq_top_iff hf M.property.iSup_toralWeightSpace).symm

/-- **There are no nonzero morphisms between type-1 modules whose weights lie in disjoint sets.** -/
theorem HasWeightsIn.hom_eq_zero (hM : HasWeightsIn S M) (hN : HasWeightsIn S' N)
    (hS : Disjoint S S') (g : M ⟶ N) : g = 0 := by
  ext m
  exact LinearMap.congr_fun (g.hom.hom.hom.eq_zero_of_toralWeightSpace_eq_bot
    M.property.iSup_toralWeightSpace fun μ hμ => by_contra fun hμ' =>
      Set.disjoint_left.mp hS (hM μ hμ) (hN μ hμ')) m

/-- **There are no nonzero morphisms between type-1 modules with weights in different cosets of the
root lattice.** -/
theorem hom_eq_zero_of_rootCoset_ne {c c' : X ⧸ Submodule.span ℤ (Set.range D.root)} (hc : c ≠ c')
    (hM : HasWeightsIn (D.rootCoset ⁻¹' {c}) M) (hN : HasWeightsIn (D.rootCoset ⁻¹' {c'}) N)
    (g : M ⟶ N) : g = 0 :=
  hM.hom_eq_zero hN ((Set.disjoint_singleton.mpr hc).preimage _) g

end TypeOneModuleCat

end TauCeti.QuantizedEnvelopingAlgebra
