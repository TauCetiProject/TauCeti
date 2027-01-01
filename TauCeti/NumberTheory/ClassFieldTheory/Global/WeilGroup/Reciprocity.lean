/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Transition
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Abelianization
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# The topological abelianization of the relative Weil group

Let `L/K` be a finite Galois extension of number fields with relative Weil extension

`1 → C_L → W_{L/K} → Gal(L/K) → 1`.

The transfer `W_{L/K} → C_L` takes values in the Galois-invariant idele classes of `L`, which are
the idele classes of `K`. This file studies the resulting homomorphism `W_{L/K} → C_K`,
`relativeGlobalWeilToIdeleClass K L`. It is continuous, open and surjective, and its kernel is the
commutator subgroup of `W_{L/K}`. Hence the commutator subgroup is closed, and the topological
abelianization of `W_{L/K}` is `C_K` as a topological group.

The homomorphism is open by the open mapping theorem, because `W_{L/K}` is `σ`-compact and `C_K` is
a Baire space. On `C_L` it is the norm `C_L → C_K`, and it is compatible with the transition maps
`W_{M/K} → W_{L/K}`.

It also recovers the global Artin map: the Artin symbol in `Gal(L/K)^ab` of the image of `w` in
`C_K` is the class of the image of `w` in `Gal(L/K)`
(`globalArtinMap_relativeGlobalWeilToIdeleClass`). The proof evaluates the transfer on a section of
the extension, where it is `∑ h, a(h, g)` for a cocycle `a` of the fundamental class, and applies
the cocycle formula `globalArtinMap_of_ideleClassExtension_eq_sum`.

**Normalization.** The global Artin map of this library is arithmetic: it sends a uniformizer at an
unramified prime to the arithmetic Frobenius. So the isomorphism with `C_K` constructed here matches
arithmetic reciprocity. The isomorphism that matches geometric reciprocity is its composite with
inversion on `C_K`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilToIdeleClass K L`: the continuous homomorphism
  `W_{L/K} → C_K` given by the transfer.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilTopologicalAbelianizationEquiv K L`: the isomorphism
  of topological groups from the topological abelianization of `W_{L/K}` to `C_K`.

## Main results

* `TauCeti.ClassFieldTheory.ideleClassExtension_relativeGlobalWeilToIdeleClass`: extended to `L`,
  the image of `w` in `C_K` is the transfer of `w`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilToIdeleClass_inl`: on `C_L` the homomorphism is the
  norm.
* `TauCeti.ClassFieldTheory.isOpenQuotientMap_relativeGlobalWeilToIdeleClass`,
  `TauCeti.ClassFieldTheory.ker_relativeGlobalWeilToIdeleClass`: it is an open quotient map whose
  kernel is the commutator subgroup.
* `TauCeti.ClassFieldTheory.isClosed_commutator_relativeGlobalWeilGroup`: the commutator subgroup
  of `W_{L/K}` is closed.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition`:
  compatibility with the transition maps, also along embeddings
  (`AlgHom.relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition`); the form for the
  isomorphisms is
  `relativeGlobalWeilTopologicalAbelianizationEquiv_map_relativeGlobalWeilTransition`.
* `TauCeti.ClassFieldTheory.globalArtinMap_relativeGlobalWeilToIdeleClass`,
  `TauCeti.ClassFieldTheory.ideleClassArtinMap_relativeGlobalWeilToIdeleClass`: compatibility with
  the global Artin map, for Galois and for abelian extensions.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open GroupExtension NumberField TauCeti.GlobalNumberFields TauCeti.GroupExtension
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-! ### The homomorphism to the idele classes of `K` -/

private theorem exists_ideleClassExtension_eq_transfer (w : RelativeGlobalWeilGroup K L) :
    ∃ c, ideleClassExtension K L c =
      (relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L) w :=
  (mem_range_ideleClassExtension_iff K L).2 fun σ ↦
    InducesAction.smul_transfer (M := IdeleClassGroup (𝓞 L) L)
      (inducesAction_relativeGlobalWeilExtension K L) σ w

/-- The homomorphism `relativeGlobalWeilToIdeleClass` without its continuity. -/
private def weilToIdeleClass : RelativeGlobalWeilGroup K L →* IdeleClassGroup (𝓞 K) K :=
  MonoidHom.codLift (P := IdeleClassGroup (𝓞 L) L)
    ((relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L) :)
    (ideleClassExtension K L) (ideleClassExtension_injective K L)
    (exists_ideleClassExtension_eq_transfer K L)

variable {K L} in
private theorem weilToIdeleClass_inl (c : IdeleClassGroup (𝓞 L) L) :
    weilToIdeleClass K L ((relativeGlobalWeilExtension K L).inl c) = ideleClassNormMap K L c := by
  refine ideleClassExtension_injective K L ?_
  -- `weilToIdeleClass` is by definition the lift of the transfer through `ideleClassExtension`.
  exact (MonoidHom.comp_codLift_apply ..).trans <|
    (InducesAction.transfer_inl (M := IdeleClassGroup (𝓞 L) L)
      (inducesAction_relativeGlobalWeilExtension K L) c).trans
    (ideleClassExtension_ideleClassNormMap K L c).symm

/-- **The homomorphism `W_{L/K} → C_K`** from the relative Weil group to the idele class group of
`K`. Its value at `w` is the idele class of `K` whose extension to `L` is the transfer of `w`
(`ideleClassExtension_relativeGlobalWeilToIdeleClass`). -/
def relativeGlobalWeilToIdeleClass : RelativeGlobalWeilGroup K L →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom := weilToIdeleClass K L
  continuous_toFun := (continuous_relativeGlobalWeilGroup_iff _).2 <|
    (continuous_ideleClassNormMap K L).congr fun c ↦ (weilToIdeleClass_inl c).symm

variable {K L}

/-- Extended to `L`, the image of `w ∈ W_{L/K}` in the idele class group of `K` is the transfer
of `w`. -/
@[simp]
theorem ideleClassExtension_relativeGlobalWeilToIdeleClass (w : RelativeGlobalWeilGroup K L) :
    ideleClassExtension K L (relativeGlobalWeilToIdeleClass K L w) =
      (relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L) w :=
  -- The homomorphism is by definition the lift of the transfer through `ideleClassExtension`.
  MonoidHom.comp_codLift_apply _ _ _ _ w

/-- On the idele class group of `L`, the homomorphism `W_{L/K} → C_K` is the norm. -/
@[simp]
theorem relativeGlobalWeilToIdeleClass_inl (c : IdeleClassGroup (𝓞 L) L) :
    relativeGlobalWeilToIdeleClass K L ((relativeGlobalWeilExtension K L).inl c) =
      ideleClassNormMap K L c :=
  weilToIdeleClass_inl c

variable (K L)

/-- The homomorphism `W_{L/K} → C_K` is surjective. -/
theorem relativeGlobalWeilToIdeleClass_surjective :
    Function.Surjective (relativeGlobalWeilToIdeleClass K L) := fun c ↦ by
  obtain ⟨w, hw⟩ : ideleClassExtension K L c ∈
      ((relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L)).range := by
    rw [range_transfer_relativeGlobalWeilExtension]
    exact fun σ ↦ smul_ideleClassExtension σ c
  exact ⟨w, ideleClassExtension_injective K L
    ((ideleClassExtension_relativeGlobalWeilToIdeleClass w).trans hw)⟩

/-- The kernel of `W_{L/K} → C_K` is the commutator subgroup of `W_{L/K}`. -/
theorem ker_relativeGlobalWeilToIdeleClass :
    (relativeGlobalWeilToIdeleClass K L :
      RelativeGlobalWeilGroup K L →* IdeleClassGroup (𝓞 K) K).ker =
      commutator (RelativeGlobalWeilGroup K L) := by
  rw [← ker_transfer_relativeGlobalWeilExtension]
  ext w
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← ideleClassExtension_relativeGlobalWeilToIdeleClass,
    map_eq_one_iff _ (ideleClassExtension_injective K L), MonoidHom.coe_ofClass]

/-- **The homomorphism `W_{L/K} → C_K` is an open quotient map.** -/
theorem isOpenQuotientMap_relativeGlobalWeilToIdeleClass :
    IsOpenQuotientMap (relativeGlobalWeilToIdeleClass K L) :=
  have hs := relativeGlobalWeilToIdeleClass_surjective K L
  have hc := map_continuous (relativeGlobalWeilToIdeleClass K L)
  ⟨hs, hc, MonoidHom.isOpenMap_of_sigmaCompact (relativeGlobalWeilToIdeleClass K L).toMonoidHom hs
    hc⟩

/-! ### The topological abelianization -/

/-- The commutator subgroup of the relative Weil group is closed. -/
theorem isClosed_commutator_relativeGlobalWeilGroup :
    IsClosed (commutator (RelativeGlobalWeilGroup K L) : Set (RelativeGlobalWeilGroup K L)) :=
  TopologicalAbelianization.isClosed_commutator_of_ker_le (A := IdeleClassGroup (𝓞 K) K)
    (relativeGlobalWeilToIdeleClass K L) (by rw [ker_relativeGlobalWeilToIdeleClass])

/-- **The topological abelianization of the relative Weil group `W_{L/K}` is the idele class group
of `K`.** The isomorphism is induced by the transfer `W_{L/K} → C_L`, through
`relativeGlobalWeilToIdeleClass K L`. -/
def relativeGlobalWeilTopologicalAbelianizationEquiv :
    TopologicalAbelianization (RelativeGlobalWeilGroup K L) ≃ₜ* IdeleClassGroup (𝓞 K) K :=
  TopologicalAbelianization.equivOfIsQuotientMap (A := IdeleClassGroup (𝓞 K) K)
    (relativeGlobalWeilToIdeleClass K L)
    (isOpenQuotientMap_relativeGlobalWeilToIdeleClass K L).isQuotientMap
    ((ker_relativeGlobalWeilToIdeleClass K L).trans_le (Subgroup.le_topologicalClosure _))

variable {K L}

/-- The isomorphism from the topological abelianization sends the class of `w` to its image in the
idele class group of `K`. -/
@[simp]
theorem relativeGlobalWeilTopologicalAbelianizationEquiv_mk (w : RelativeGlobalWeilGroup K L) :
    relativeGlobalWeilTopologicalAbelianizationEquiv K L
      (w : TopologicalAbelianization (RelativeGlobalWeilGroup K L)) =
        relativeGlobalWeilToIdeleClass K L w := by
  simp [relativeGlobalWeilTopologicalAbelianizationEquiv]

/-- The inverse isomorphism sends the image of `w` in the idele class group of `K` to the class of
`w`. -/
@[simp]
theorem relativeGlobalWeilTopologicalAbelianizationEquiv_symm_apply
    (w : RelativeGlobalWeilGroup K L) :
    (relativeGlobalWeilTopologicalAbelianizationEquiv K L).symm
      (relativeGlobalWeilToIdeleClass K L w) = w := by
  rw [ContinuousMulEquiv.symm_apply_eq, relativeGlobalWeilTopologicalAbelianizationEquiv_mk]

/-- The inverse isomorphism sends the norm of an idele class `c` of `L` to the class of `c`. -/
@[simp]
theorem relativeGlobalWeilTopologicalAbelianizationEquiv_symm_ideleClassNormMap
    (c : IdeleClassGroup (𝓞 L) L) :
    (relativeGlobalWeilTopologicalAbelianizationEquiv K L).symm (ideleClassNormMap K L c) =
      (relativeGlobalWeilExtension K L).inl c := by
  rw [← relativeGlobalWeilToIdeleClass_inl,
    relativeGlobalWeilTopologicalAbelianizationEquiv_symm_apply]

/-! ### Compatibility with the transition maps -/

/-- **The homomorphisms `W_{M/K} → C_K` are compatible in towers**: the homomorphism of `M/K` is
the transition map `W_{M/K} → W_{L/K}` followed by the homomorphism of `L/K`. -/
@[simp]
theorem relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition (M : Type) [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (w : RelativeGlobalWeilGroup K M) :
    relativeGlobalWeilToIdeleClass K L (relativeGlobalWeilTransition K L M w) =
      relativeGlobalWeilToIdeleClass K M w := by
  refine ideleClassExtension_injective K M ?_
  rw [ideleClassExtension_relativeGlobalWeilToIdeleClass, ← ideleClassExtension_comp K L M,
    MonoidHom.comp_apply, ideleClassExtension_relativeGlobalWeilToIdeleClass]
  exact (isTransferHom_relativeGlobalWeilTransition K L M).map_transfer
    (AlgEquiv.restrictNormalHom_surjective M) w

/-- The homomorphisms `W_{M/K} → C_K` are compatible with the transition map along an embedding
`j : L → M`. -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition {M : Type}
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (j : L →ₐ[K] M)
    (w : RelativeGlobalWeilGroup K M) :
    relativeGlobalWeilToIdeleClass K L (j.relativeGlobalWeilTransition w) =
      relativeGlobalWeilToIdeleClass K M w :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  have hj : IsScalarTower.toAlgHom K L M = j := AlgHom.ext fun _ ↦ rfl
  by rw [← hj, AlgHom.relativeGlobalWeilTransition_toAlgHom,
    ClassFieldTheory.relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition]

/-- For `w ∈ W_{M/K}`, the inverse isomorphism of `L/K` sends the image of `w` in the idele class
group of `K` to the class of the image of `w` in `W_{L/K}`. -/
@[simp]
theorem relativeGlobalWeilTopologicalAbelianizationEquiv_symm_apply_relativeGlobalWeilTransition
    (M : Type) [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K M] (w : RelativeGlobalWeilGroup K M) :
    (relativeGlobalWeilTopologicalAbelianizationEquiv K L).symm
      (relativeGlobalWeilToIdeleClass K M w) = relativeGlobalWeilTransition K L M w := by
  rw [← relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition (L := L),
    relativeGlobalWeilTopologicalAbelianizationEquiv_symm_apply]

/-- **The isomorphisms with `C_K` are compatible in towers**: the isomorphism of `M/K` is the map of
topological abelianizations induced by `W_{M/K} → W_{L/K}` followed by the isomorphism of `L/K`. -/
@[simp]
theorem relativeGlobalWeilTopologicalAbelianizationEquiv_map_relativeGlobalWeilTransition
    (M : Type) [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K M] (x : TopologicalAbelianization (RelativeGlobalWeilGroup K M)) :
    relativeGlobalWeilTopologicalAbelianizationEquiv K L
      (TopologicalAbelianization.map (relativeGlobalWeilTransition K L M : _ →* _)
        (map_continuous (relativeGlobalWeilTransition K L M)) x) =
      relativeGlobalWeilTopologicalAbelianizationEquiv K M x := by
  induction x using QuotientGroup.induction_on with | H w => ?_
  rw [TopologicalAbelianization.map_mk, relativeGlobalWeilTopologicalAbelianizationEquiv_mk,
    relativeGlobalWeilTopologicalAbelianizationEquiv_mk, MonoidHom.coe_ofClass,
    relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition]

/-! ### Compatibility with the global Artin map -/

/-- The Artin compatibility on the values of the normalization of a section, by the cocycle
formula. -/
private theorem globalArtinMap_relativeGlobalWeilToIdeleClass_section
    (ι : L →ₐ[K] SeparableClosure K) (τ : (relativeGlobalWeilExtension K L).Section)
    (g : Gal(L/K)) :
    globalArtinMap K L ι (.ofMul (relativeGlobalWeilToIdeleClass K L (normalizeSection τ g))) =
      .ofMul (Group.Abelianization.of g) := by
  let σ := normalizeSection τ
  have hσ : σ 1 = 1 := normalizeSection_one τ
  refine globalArtinMap_of_ideleClassExtension_eq_sum ι (a := (factorSet σ hσ
    (inducesAction_relativeGlobalWeilExtension K L)).toCocycles₂)
    ((FactorSet.cohomologyClass_def _).symm.trans
      (cohomologyClass_factorSet_relativeGlobalWeilExtension K L σ hσ)) g ?_
  rw [ideleClassExtension_relativeGlobalWeilToIdeleClass]
  -- The carrier of `ideleClassRep K L` is `Additive (IdeleClassGroup (𝓞 L) L)` by definition, so
  -- the goal is read as an equation there.
  refine (congrArg Additive.ofMul (Section.transfer_section
    (M := IdeleClassGroup (𝓞 L) L) σ g)).trans ?_
  rw [ofMul_prod]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [FactorSet.coe_toCocycles₂, coe_factorSet]

/-- **The Weil group recovers the global Artin map.** The global Artin symbol in `Gal(L/K)^ab` of
the image of `w ∈ W_{L/K}` in `C_K` is the class of the image of `w` in `Gal(L/K)`. -/
@[simp]
theorem globalArtinMap_relativeGlobalWeilToIdeleClass (ι : L →ₐ[K] SeparableClosure K)
    (w : RelativeGlobalWeilGroup K L) :
    globalArtinMap K L ι (.ofMul (relativeGlobalWeilToIdeleClass K L w)) =
      .ofMul (Group.Abelianization.of ((relativeGlobalWeilExtension K L).rightHom w)) := by
  let σ := normalizeSection (relativeGlobalWeilExtension K L).surjInvRightHom
  -- Every element is a value of the section up to an idele class of `L`, whose image is a norm.
  obtain ⟨c, hc⟩ := (relativeGlobalWeilExtension K L).exists_eq_inl_mul_of_rightHom_eq
    (e := w) (e' := σ ((relativeGlobalWeilExtension K L).rightHom w))
    (Section.rightHom_section _ _).symm
  have hn : globalArtinMap K L ι (.ofMul (ideleClassNormMap K L c)) = 0 :=
    (globalArtinMap_eq_zero_iff K L ι _).2 ⟨c, rfl⟩
  rw [(congrArg (relativeGlobalWeilToIdeleClass K L) hc).trans (map_mul _ _ _),
    relativeGlobalWeilToIdeleClass_inl, ofMul_mul, map_add, hn, zero_add,
    globalArtinMap_relativeGlobalWeilToIdeleClass_section]

open scoped IsMulCommutative in
/-- **The Weil group of an abelian extension recovers the global Artin map**: the global Artin
symbol in `Gal(L/K)` of the image of `w ∈ W_{L/K}` in `C_K` is the image of `w` in `Gal(L/K)`. -/
@[simp]
theorem ideleClassArtinMap_relativeGlobalWeilToIdeleClass {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (w : RelativeGlobalWeilGroup K L) :
    ideleClassArtinMap K L (relativeGlobalWeilToIdeleClass K L w) =
      (relativeGlobalWeilExtension K L).rightHom w := by
  refine Group.Abelianization.of_injective ?_
  rw [of_ideleClassArtinMap K L IsSepClosed.lift, globalArtinMap_relativeGlobalWeilToIdeleClass,
    toMul_ofMul]

end TauCeti.ClassFieldTheory
