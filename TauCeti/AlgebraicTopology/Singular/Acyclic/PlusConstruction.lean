/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.Singular.Acyclic.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence

/-!
# Recognising plus constructions

Let `P` be a subgroup of the fundamental group of a space `X` at `x`. A map `f : X → Y` is a **plus
construction** of `X` relative to `P` (`ContinuousMap.IsPlusConstruction`) if it is acyclic and the
kernel of `π₁(X, x) → π₁(Y, f x)` is `P`. This is a property of a given map: this file does not
construct such a map for given `X` and `P`.

The kernel of an acyclic map on fundamental groups is perfect, so a plus construction relative to
`P` can exist only if `P` is perfect and normal. Acyclic maps are surjective on fundamental
groups, so a plus construction relative to `P` identifies `π₁(Y, f x)` with `π₁(X, x) ⧸ P`.

The predicate depends only on the homotopy class of `f`, it can be moved along paths in `X`, and it
is compatible with composition. At the two extreme subgroups it takes a familiar form: for a
path-connected source, a plus construction relative to the trivial subgroup is the same as a weak
homotopy equivalence, and a map to a contractible space is a plus construction relative to the whole
fundamental group exactly when its source is an acyclic space.

## Main definitions

* `ContinuousMap.IsPlusConstruction f x P`: the map `f` is acyclic and `P` is the kernel of the map
  it induces on `π₁(X, x)`.
* `ContinuousMap.IsPlusConstruction.quotientEquiv`: the isomorphism `π₁(X, x) ⧸ P ≃* π₁(Y, f x)`.

## Main results

* `ContinuousMap.IsPlusConstruction.isPerfect`, `ContinuousMap.IsPlusConstruction.normal`: the
  subgroup `P` is perfect and normal.
* `ContinuousMap.Homotopic.isPlusConstruction_iff`: homotopy invariance.
* `ContinuousMap.isPlusConstruction_basepointChangeSubgroup_iff`: change of base point.
* `ContinuousMap.IsAcyclicMap.isPlusConstruction_precomp_iff`,
  `ContinuousMap.IsWeakHomotopyEquivalence.isPlusConstruction_comp_iff`: composition with an
  acyclic map on the right and with a weak homotopy equivalence on the left.
* `ContinuousMap.isPlusConstruction_bot_iff`, `ContinuousMap.isPlusConstruction_top_iff`: the
  extreme cases.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4.1.
* D. Quillen, *Cohomology of groups*, Actes du Congrès International des Mathématiciens (Nice,
  1970), Tome 2, 47–51.
-/

public section

open TauCeti

universe u

namespace ContinuousMap

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} {g : C(Y, Z)} {x : X} {P : Subgroup (FundamentalGroup X x)}

/-- A map `f : X → Y` is a **plus construction** relative to a subgroup `P` of `π₁(X, x)` if it is
acyclic and the kernel of the induced map `π₁(X, x) → π₁(Y, f x)` is `P`. -/
@[mk_iff]
structure IsPlusConstruction (f : C(X, Y)) (x : X) (P : Subgroup (FundamentalGroup X x)) :
    Prop where
  /-- A plus construction is an acyclic map. -/
  isAcyclicMap : f.IsAcyclicMap
  /-- A plus construction relative to `P` kills exactly the loops in `P`. -/
  ker_eq : (FundamentalGroup.map f x).ker = P

/-- An acyclic map is a plus construction relative to its kernel on the fundamental group. -/
theorem IsAcyclicMap.isPlusConstruction (hf : f.IsAcyclicMap) (x : X) :
    f.IsPlusConstruction x (FundamentalGroup.map f x).ker :=
  ⟨hf, rfl⟩

namespace IsPlusConstruction

/-- A loop is killed by a plus construction relative to `P` exactly when its class is in `P`. -/
theorem map_eq_one_iff (h : f.IsPlusConstruction x P) {a : FundamentalGroup X x} :
    FundamentalGroup.map f x a = 1 ↔ a ∈ P := by
  rw [← MonoidHom.mem_ker, h.ker_eq]

/-- **A plus construction relative to `P` exists only if `P` is perfect.** -/
theorem isPerfect (h : f.IsPlusConstruction x P) : Group.IsPerfect P :=
  h.ker_eq ▸ h.isAcyclicMap.isPerfect_ker_fundamentalGroupMap x

/-- A plus construction relative to `P` exists only if `P` is normal. -/
theorem normal (h : f.IsPlusConstruction x P) : P.Normal :=
  h.ker_eq ▸ MonoidHom.normal_ker _

/-! ### The fundamental group of a plus construction -/

/-- **The fundamental group of a plus construction** relative to `P` is `π₁(X, x) ⧸ P`. -/
noncomputable def quotientEquiv [P.Normal] (h : f.IsPlusConstruction x P) :
    FundamentalGroup X x ⧸ P ≃* FundamentalGroup Y (f x) :=
  QuotientGroup.liftEquiv P (h.isAcyclicMap.surjective_fundamentalGroupMap x) h.ker_eq.symm

@[simp]
theorem quotientEquiv_mk [P.Normal] (h : f.IsPlusConstruction x P) (a : FundamentalGroup X x) :
    h.quotientEquiv (a : FundamentalGroup X x ⧸ P) = FundamentalGroup.map f x a := by
  rw [quotientEquiv, QuotientGroup.liftEquiv_coe]

@[simp]
theorem quotientEquiv_symm_map [P.Normal] (h : f.IsPlusConstruction x P)
    (a : FundamentalGroup X x) :
    h.quotientEquiv.symm (FundamentalGroup.map f x a) = (a : FundamentalGroup X x ⧸ P) := by
  rw [MulEquiv.symm_apply_eq, quotientEquiv_mk]

/-- Under the identification of the fundamental group of a plus construction with a quotient of
`π₁(X, x)`, the map induced by the plus construction is the quotient map. -/
theorem quotientEquiv_comp_mk' [P.Normal] (h : f.IsPlusConstruction x P) :
    (h.quotientEquiv : _ →* _).comp (QuotientGroup.mk' P) = FundamentalGroup.map f x :=
  MonoidHom.ext h.quotientEquiv_mk

end IsPlusConstruction

/-! ### Homotopy invariance, change of base point and composition -/

/-- **Being a plus construction is invariant under homotopy.** -/
theorem Homotopic.isPlusConstruction_iff {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) :
    f₀.IsPlusConstruction x P ↔ f₁.IsPlusConstruction x P := by
  rw [ContinuousMap.isPlusConstruction_iff, ContinuousMap.isPlusConstruction_iff,
    h.isAcyclicMap_iff, h.ker_fundamentalGroupMap]

/-- **Change of base point.** Along a path from `x` to `x'`, being a plus construction relative to
`P` at `x` is the same as being one relative to the transported subgroup at `x'`. -/
theorem isPlusConstruction_basepointChangeSubgroup_iff {x' : X} (γ : Path x x') :
    f.IsPlusConstruction x' (FundamentalGroup.basepointChangeSubgroup γ P) ↔
      f.IsPlusConstruction x P := by
  rw [isPlusConstruction_iff, isPlusConstruction_iff,
    ← FundamentalGroup.basepointChangeSubgroup_ker_map f γ,
    (FundamentalGroup.basepointChangeSubgroup_injective γ).eq_iff]

/-- **Composition with an acyclic map.** If `f` is acyclic, then `g ∘ f` is a plus construction
relative to the preimage of a subgroup `Q` of `π₁(Y, f x)` exactly when `g` is one relative to
`Q`. -/
theorem IsAcyclicMap.isPlusConstruction_precomp_iff (hf : f.IsAcyclicMap)
    {Q : Subgroup (FundamentalGroup Y (f x))} :
    (g.comp f).IsPlusConstruction x (Q.comap (FundamentalGroup.map f x)) ↔
      g.IsPlusConstruction (f x) Q := by
  rw [isPlusConstruction_iff, isPlusConstruction_iff, hf.precomp_iff, FundamentalGroup.map_comp,
    ← MonoidHom.comap_ker,
    (Subgroup.comap_injective (hf.surjective_fundamentalGroupMap x)).eq_iff]

/-- **Composition with a weak homotopy equivalence.** If `g` is a weak homotopy equivalence, then
`g ∘ f` is a plus construction relative to `P` exactly when `f` is. -/
theorem IsWeakHomotopyEquivalence.isPlusConstruction_comp_iff
    (hg : g.IsWeakHomotopyEquivalence) :
    (g.comp f).IsPlusConstruction x P ↔ f.IsPlusConstruction x P := by
  rw [isPlusConstruction_iff, isPlusConstruction_iff, hg.isAcyclicMap_comp_iff,
    FundamentalGroup.map_comp, MonoidHom.ker_comp_of_injective _ _
      (hg.fundamentalGroup_map_bijective (f x)).injective]

/-! ### The trivial subgroup and the whole fundamental group -/

/-- A weak homotopy equivalence is a plus construction relative to the trivial subgroup, at every
base point. -/
theorem IsWeakHomotopyEquivalence.isPlusConstruction_bot (hf : f.IsWeakHomotopyEquivalence)
    (x : X) : f.IsPlusConstruction x ⊥ :=
  ⟨hf.isAcyclicMap, (MonoidHom.ker_eq_bot_iff _).2 (hf.fundamentalGroup_map_bijective x).injective⟩

/-- The identity is a plus construction relative to the trivial subgroup. -/
theorem isPlusConstruction_id (x : X) : (ContinuousMap.id X).IsPlusConstruction x ⊥ :=
  IsWeakHomotopyEquivalence.id.isPlusConstruction_bot x

/-- **For a path-connected source, the plus constructions relative to the trivial subgroup are the
weak homotopy equivalences.** -/
theorem isPlusConstruction_bot_iff [PathConnectedSpace X] :
    f.IsPlusConstruction x ⊥ ↔ f.IsWeakHomotopyEquivalence :=
  ⟨fun h ↦ (h.isAcyclicMap.isWeakHomotopyEquivalence_iff_injective x).2
    ((MonoidHom.ker_eq_bot_iff _).1 h.ker_eq), fun h ↦ h.isPlusConstruction_bot x⟩

/-- **A map to a contractible space is a plus construction relative to the whole fundamental group
exactly when its source is acyclic.** -/
theorem isPlusConstruction_top_iff [ContractibleSpace Y] :
    f.IsPlusConstruction x ⊤ ↔ IsAcyclicSpace X := by
  rw [isPlusConstruction_iff, isAcyclicMap_iff_isAcyclicSpace, and_iff_left_iff_imp]
  exact fun _ ↦ MonoidHom.ker_eq_top_iff.2 (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)

end ContinuousMap
