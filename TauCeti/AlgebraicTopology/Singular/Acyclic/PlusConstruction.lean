/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.Singular.Acyclic.Extension
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence

/-!
# Plus constructions and their universal property

Let `P` be a subgroup of the fundamental group of a space `X` at `x`. A map `f : X → Y` is a **plus
construction** of `X` relative to `P` (`ContinuousMap.IsPlusConstruction`) if it is acyclic and the
kernel of `π₁(X, x) → π₁(Y, f x)` is `P`. This is a property of a given map. For a space
`X` of CW type such a map exists for every perfect normal `P`, see
`TauCeti.exists_isPlusConstruction` in `TauCeti.AlgebraicTopology.PlusConstruction.Acyclic`.

The kernel of an acyclic map on fundamental groups is perfect, so a plus construction relative to
`P` can exist only if `P` is perfect and normal. Acyclic maps are surjective on fundamental
groups, so a plus construction relative to `P` identifies `π₁(Y, f x)` with `π₁(X, x) ⧸ P`.

The predicate depends only on the homotopy class of `f`, it can be moved along paths in `X`, and it
is compatible with composition. At the two extreme subgroups it takes a familiar form: for a
path-connected source, a plus construction relative to the trivial subgroup is the same as a weak
homotopy equivalence, and a map to a contractible space is a plus construction relative to the whole
fundamental group exactly when its source is an acyclic space.

Between spaces of CW type, with `X` path-connected, a plus construction `f : X → Y` relative to `P`
has a **universal property** in the homotopy category: a map `g : X → Z` factors through `f` up to
homotopy exactly when it kills `P` on fundamental groups, and the factorization is unique up to
homotopy. Here `Z` is an arbitrary space. This is the case of a plus construction of the results on
acyclic maps in `TauCeti.AlgebraicTopology.Singular.Acyclic.Extension`. It follows that two plus
constructions of `X` relative to `P` are homotopy equivalent under `X`, and that plus constructions
are functorial up to homotopy.

## Main definitions

* `ContinuousMap.IsPlusConstruction f x P`: the map `f` is acyclic and `P` is the kernel of the map
  it induces on `π₁(X, x)`.
* `ContinuousMap.IsPlusConstruction.quotientEquiv`: the isomorphism `π₁(X, x) ⧸ P ≃* π₁(Y, f x)`.
* `ContinuousMap.IsPlusConstruction.lift`: the map `Y → Z` induced by a map `X → Z` which kills `P`.
* `ContinuousMap.IsPlusConstruction.homotopyEquiv`: the homotopy equivalence between the targets of
  two plus constructions of `X` relative to `P`.
* `ContinuousMap.IsPlusConstruction.map`: the map of plus constructions induced by a map `X → X'`.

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
* `ContinuousMap.IsPlusConstruction.exists_comp_homotopic_iff`,
  `ContinuousMap.IsPlusConstruction.lift_comp_homotopic`,
  `ContinuousMap.IsPlusConstruction.homotopic_lift`: **the universal property**.
* `ContinuousMap.IsPlusConstruction.isWeakHomotopyEquivalence_lift_iff`: the induced map `Y → Z` is
  a weak homotopy equivalence exactly when `X → Z` is a plus construction relative to `P`.
* `ContinuousMap.IsPlusConstruction.contractibleSpace_iff`: the target of a plus construction
  relative to the whole fundamental group, if it has CW type, is contractible exactly when the
  source is acyclic.
* `ContinuousMap.IsPlusConstruction.map_id_homotopic`,
  `ContinuousMap.IsPlusConstruction.map_comp_map_homotopic`: functoriality up to homotopy.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4.1 and Theorem 1.5.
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

/-- The loops which a map `φ` sends into `P` are those killed by the composite of `φ` with a plus
construction relative to `P`. -/
theorem comap_eq_ker_map_comp {φ : C(Z, X)} {z : Z} {P : Subgroup (FundamentalGroup X (φ z))}
    (h : f.IsPlusConstruction (φ z) P) :
    P.comap (FundamentalGroup.map φ z) = (FundamentalGroup.map (f.comp φ) z).ker := by
  rw [FundamentalGroup.map_comp, ← MonoidHom.comap_ker, h.ker_eq]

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
    FundamentalGroup.ker_map_comp_of_injective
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

/-- **The target of a plus construction relative to the whole fundamental group is contractible
exactly when the source is acyclic**, for a target of CW type. -/
theorem IsPlusConstruction.contractibleSpace_iff [CWType Y] (h : f.IsPlusConstruction x ⊤) :
    ContractibleSpace Y ↔ IsAcyclicSpace X := by
  refine ⟨fun _ ↦ isPlusConstruction_top_iff.1 h, fun _ ↦ ?_⟩
  have := h.isAcyclicMap.pathConnectedSpace_iff.1 inferInstance
  let c : C(Y, PUnit.{u + 1}) := ContinuousMap.const Y PUnit.unit
  -- Since `f` and the map from `X` to a point are both plus constructions relative to `⊤`, the map
  -- from `Y` to a point is one relative to `⊥`.
  have hc : c.IsPlusConstruction (f x) ⊥ := by
    rw [← h.isAcyclicMap.isPlusConstruction_precomp_iff, MonoidHom.comap_bot, h.ker_eq]
    exact isPlusConstruction_top_iff.2 ‹_›
  exact (isPlusConstruction_bot_iff.1 hc).homotopyEquiv.contractibleSpace

/-! ### The universal property -/

section Lift

variable {W X' Y' X'' Y'' : Type u} [TopologicalSpace W] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace X''] [TopologicalSpace Y''] [CWType X] [CWType Y] [PathConnectedSpace X]

namespace IsPlusConstruction

/-- **The universal property of the plus construction, existence.** Let `f : X → Y` be a plus
construction relative to `P` between spaces of CW type, with `X` path-connected. A map `g : X → Z`
to an arbitrary space factors through `f` up to homotopy exactly when it kills `P` on fundamental
groups. The factorization is unique up to homotopy, see
`ContinuousMap.IsAcyclicMap.homotopic_of_comp_homotopic`. -/
theorem exists_comp_homotopic_iff (h : f.IsPlusConstruction x P) (g : C(X, Z)) :
    (∃ k : C(Y, Z), (k.comp f).Homotopic g) ↔ P ≤ (FundamentalGroup.map g x).ker := by
  rw [h.isAcyclicMap.exists_comp_homotopic_iff g x, h.ker_eq]

/-- **The universal property of the plus construction.** The map `Y → Z` induced by a map
`g : X → Z` which kills `P` on fundamental groups, for a plus construction `f : X → Y` relative to
`P`. Its composite with `f` is homotopic to `g`
(`ContinuousMap.IsPlusConstruction.lift_comp_homotopic`), and it is determined up to homotopy by
this property (`ContinuousMap.IsPlusConstruction.homotopic_lift`). -/
noncomputable def lift (h : f.IsPlusConstruction x P) (g : C(X, Z))
    (hg : P ≤ (FundamentalGroup.map g x).ker) : C(Y, Z) :=
  ((h.exists_comp_homotopic_iff g).2 hg).choose

variable {g : C(X, Z)} {hg : P ≤ (FundamentalGroup.map g x).ker}

variable (g hg) in
/-- The map induced by `g` extends `g` along the plus construction, up to homotopy. -/
theorem lift_comp_homotopic (h : f.IsPlusConstruction x P) :
    ((h.lift g hg).comp f).Homotopic g :=
  ((h.exists_comp_homotopic_iff g).2 hg).choose_spec

/-- **Uniqueness of the induced map.** Every map `k : Y → Z` with `k ∘ f ≃ g` is homotopic to the
map induced by `g`. -/
theorem homotopic_lift (h : f.IsPlusConstruction x P)
    (hg : P ≤ (FundamentalGroup.map g x).ker) {k : C(Y, Z)} (hk : (k.comp f).Homotopic g) :
    k.Homotopic (h.lift g hg) :=
  h.isAcyclicMap.homotopic_of_comp_homotopic (hk.trans (h.lift_comp_homotopic g hg).symm)

variable (g hg) in
/-- Two induced maps are homotopic exactly when the maps that induce them are. -/
@[simp]
theorem lift_homotopic_lift_iff (h : f.IsPlusConstruction x P) (g' : C(X, Z))
    (hg' : P ≤ (FundamentalGroup.map g' x).ker) :
    (h.lift g hg).Homotopic (h.lift g' hg') ↔ g.Homotopic g' := by
  rw [← h.isAcyclicMap.comp_homotopic_comp_iff]
  have e := h.lift_comp_homotopic g hg
  have e' := h.lift_comp_homotopic g' hg'
  exact ⟨fun H ↦ (e.symm.trans H).trans e', fun H ↦ (e.trans H).trans e'.symm⟩

/-- The map induced by the plus construction itself is homotopic to the identity. -/
theorem lift_self_homotopic (h : f.IsPlusConstruction x P) :
    (h.lift f h.ker_eq.ge).Homotopic (.id Y) :=
  (h.homotopic_lift _ (by rw [id_comp])).symm

/-- Induced maps are natural in the target: `k ∘ lift g` is homotopic to the map induced by
`k ∘ g`. -/
theorem comp_lift_homotopic (h : f.IsPlusConstruction x P)
    (hg : P ≤ (FundamentalGroup.map g x).ker) (k : C(Z, W))
    (hkg : P ≤ (FundamentalGroup.map (k.comp g) x).ker) :
    (k.comp (h.lift g hg)).Homotopic (h.lift (k.comp g) hkg) :=
  h.homotopic_lift hkg <| by
    rw [comp_assoc]
    exact (Homotopic.refl k).comp (h.lift_comp_homotopic g hg)

/-- The map induced by `g` is acyclic exactly when `g` is. -/
@[simp]
theorem isAcyclicMap_lift_iff (h : f.IsPlusConstruction x P) :
    (h.lift g hg).IsAcyclicMap ↔ g.IsAcyclicMap := by
  rw [← h.isAcyclicMap.precomp_iff, (h.lift_comp_homotopic g hg).isAcyclicMap_iff]

/-- **Recognition of plus constructions.** The map induced by `g` is a weak homotopy equivalence
exactly when `g` is itself a plus construction relative to `P`. -/
@[simp]
theorem isWeakHomotopyEquivalence_lift_iff (h : f.IsPlusConstruction x P) :
    (h.lift g hg).IsWeakHomotopyEquivalence ↔ g.IsPlusConstruction x P := by
  have := h.isAcyclicMap.pathConnectedSpace_iff.1 ‹_›
  rw [← isPlusConstruction_bot_iff (x := f x), ← h.isAcyclicMap.isPlusConstruction_precomp_iff,
    MonoidHom.comap_bot, h.ker_eq, (h.lift_comp_homotopic g hg).isPlusConstruction_iff]

/-! ### Uniqueness up to homotopy equivalence -/

section HomotopyEquiv

variable [CWType Y'] {f' : C(X, Y')}

/-- The maps between two plus constructions which they induce on each other are mutually inverse up
to homotopy. -/
private theorem lift_comp_lift_homotopic (h : f.IsPlusConstruction x P)
    (h' : f'.IsPlusConstruction x P) :
    ((h'.lift f h.ker_eq.ge).comp (h.lift f' h'.ker_eq.ge)).Homotopic (.id Y) := by
  refine h.isAcyclicMap.homotopic_of_comp_homotopic ?_
  rw [comp_assoc, id_comp]
  exact ((Homotopic.refl _).comp (h.lift_comp_homotopic f' h'.ker_eq.ge)).trans
    (h'.lift_comp_homotopic f h.ker_eq.ge)

/-- **The plus construction is unique up to homotopy equivalence under `X`**: the homotopy
equivalence between the targets of two plus constructions `f` and `f'` of `X` relative to `P`. Its
composite with `f` is homotopic to `f'`
(`ContinuousMap.IsPlusConstruction.homotopyEquiv_comp_homotopic`). -/
noncomputable def homotopyEquiv (h : f.IsPlusConstruction x P) (h' : f'.IsPlusConstruction x P) :
    Y ≃ₕ Y' where
  toFun := h.lift f' h'.ker_eq.ge
  invFun := h'.lift f h.ker_eq.ge
  left_inv := h.lift_comp_lift_homotopic h'
  right_inv := h'.lift_comp_lift_homotopic h

@[simp]
theorem homotopyEquiv_toFun (h : f.IsPlusConstruction x P) (h' : f'.IsPlusConstruction x P) :
    (h.homotopyEquiv h').toFun = h.lift f' h'.ker_eq.ge :=
  (rfl)

@[simp]
theorem homotopyEquiv_symm (h : f.IsPlusConstruction x P) (h' : f'.IsPlusConstruction x P) :
    (h.homotopyEquiv h').symm = h'.homotopyEquiv h :=
  (rfl)

/-- The homotopy equivalence between two plus constructions is compatible with the maps from `X`, up
to homotopy. By `ContinuousMap.IsPlusConstruction.homotopic_lift` it is determined up to homotopy by
this property. -/
theorem homotopyEquiv_comp_homotopic (h : f.IsPlusConstruction x P)
    (h' : f'.IsPlusConstruction x P) : ((h.homotopyEquiv h').toFun.comp f).Homotopic f' :=
  h.lift_comp_homotopic f' h'.ker_eq.ge

end HomotopyEquiv

/-! ### Functoriality up to homotopy -/

section Map

variable {f' : C(X', Y')} {f'' : C(X'', Y'')} {φ : C(X, X')} {ψ : C(X', X'')}
  {P' : Subgroup (FundamentalGroup X' (φ x))} {P'' : Subgroup (FundamentalGroup X'' (ψ (φ x)))}

/-- **Functoriality of the plus construction.** The map `Y → Y'` induced by a map `φ : X → X'` which
sends `P` into `P'`, for plus constructions `f : X → Y` relative to `P` and `f' : X' → Y'` relative
to `P'`. The square which it forms with `φ`, `f` and `f'` commutes up to homotopy
(`ContinuousMap.IsPlusConstruction.map_comp_homotopic`), and it is determined up to homotopy by this
property (`ContinuousMap.IsPlusConstruction.homotopic_map`). -/
noncomputable def map (h : f.IsPlusConstruction x P) (h' : f'.IsPlusConstruction (φ x) P')
    (hφ : P ≤ P'.comap (FundamentalGroup.map φ x)) : C(Y, Y') :=
  h.lift (f'.comp φ) (hφ.trans_eq h'.comap_eq_ker_map_comp)

/-- The square formed by `φ`, the induced map and the two plus constructions commutes up to
homotopy. -/
theorem map_comp_homotopic (h : f.IsPlusConstruction x P) (h' : f'.IsPlusConstruction (φ x) P')
    (hφ : P ≤ P'.comap (FundamentalGroup.map φ x)) :
    ((h.map h' hφ).comp f).Homotopic (f'.comp φ) :=
  h.lift_comp_homotopic _ _

/-- Every map `k : Y → Y'` with `k ∘ f ≃ f' ∘ φ` is homotopic to the map induced by `φ`. -/
theorem homotopic_map (h : f.IsPlusConstruction x P) (h' : f'.IsPlusConstruction (φ x) P')
    (hφ : P ≤ P'.comap (FundamentalGroup.map φ x)) {k : C(Y, Y')}
    (hk : (k.comp f).Homotopic (f'.comp φ)) : k.Homotopic (h.map h' hφ) :=
  h.homotopic_lift _ hk

/-- Homotopic maps induce homotopic maps of plus constructions. -/
theorem map_homotopic_map (h : f.IsPlusConstruction x P) {φ' : C(X, X')}
    {Q' : Subgroup (FundamentalGroup X' (φ' x))} (h₁ : f'.IsPlusConstruction (φ x) P')
    (h₂ : f'.IsPlusConstruction (φ' x) Q') (hφ : P ≤ P'.comap (FundamentalGroup.map φ x))
    (hφ' : P ≤ Q'.comap (FundamentalGroup.map φ' x)) (H : φ.Homotopic φ') :
    (h.map h₁ hφ).Homotopic (h.map h₂ hφ') :=
  h.homotopic_map h₂ hφ' ((h.map_comp_homotopic h₁ hφ).trans ((Homotopic.refl f').comp H))

/-- **The identity induces the identity up to homotopy.** -/
theorem map_id_homotopic (h : f.IsPlusConstruction x P) :
    (h.map (φ := .id X) h (by
      rw [FundamentalGroup.map_id]
      -- The base point `(.id X) x` is `x` by definition only, so `rw` cannot use `comap_id`.
      exact (Subgroup.comap_id P).ge)).Homotopic (.id Y) :=
  (h.homotopic_map (φ := .id X) h _ (by rw [id_comp, comp_id])).symm

/-- **Composites induce composites up to homotopy.** -/
theorem map_comp_map_homotopic [CWType X'] [CWType Y'] [PathConnectedSpace X']
    (h : f.IsPlusConstruction x P) (h' : f'.IsPlusConstruction (φ x) P')
    (h'' : f''.IsPlusConstruction (ψ (φ x)) P'') (hφ : P ≤ P'.comap (FundamentalGroup.map φ x))
    (hψ : P' ≤ P''.comap (FundamentalGroup.map ψ (φ x))) :
    ((h'.map h'' hψ).comp (h.map h' hφ)).Homotopic
      (h.map (φ := ψ.comp φ) h'' (by
        rw [FundamentalGroup.map_comp, ← Subgroup.comap_comap]
        exact hφ.trans (Subgroup.comap_mono hψ))) := by
  refine h.homotopic_map (φ := ψ.comp φ) h'' _ ?_
  rw [comp_assoc, ← comp_assoc f'']
  have e := (Homotopic.refl (h'.map h'' hψ)).comp (h.map_comp_homotopic h' hφ)
  rw [← comp_assoc _ f' φ] at e
  exact e.trans ((h'.map_comp_homotopic h'' hψ).comp (.refl φ))

end Map

end IsPlusConstruction

end Lift

end ContinuousMap
