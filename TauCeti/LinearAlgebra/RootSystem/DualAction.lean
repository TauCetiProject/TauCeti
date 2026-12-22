/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.LinearAlgebra.RootSystem.Flip
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# The dual Galois action on a based root datum

Let `P` be a root pairing, for instance the absolute root datum `(X^*, Φ, X_*, Φ^∨)` of a
reductive group over a field `K`, and let `μ : Γ →* P.Aut` be an action of a group `Γ` on it, for
instance the action of the absolute Galois group of `K`. The **dual action**
`RootPairing.dualGaloisAction μ : Γ →* P.flip.Aut` on the dual root datum `P.flip` is the composite
of `μ` with the isomorphism `RootPairing.Equiv.autFlip P : P.Aut ≃* P.flip.Aut`. An element `σ` of
`Γ` acts through it on the cocharacters by the inverse transpose of its action on the characters,
so the two actions are contragredient for the evaluation pairing, and it permutes the coroots as it
permutes the roots.

The dual action inherits the properties of `μ` from which the Langlands dual group with its Galois
action is built.

* If `μ` preserves a base `b` of `P`, its dual preserves the dual base `b.flip`. The isomorphism
  `autFlip` restricts to an isomorphism `RootPairing.Base.basedAutFlip` between the automorphism
  groups of the based root data `(P, b)` and `(P.flip, b.flip)`.
* The dual action has the same kernel as `μ`. In particular it is trivial if and only if `μ` is,
  its image is finite if and only if that of `μ` is, and it factors through a quotient of `Γ` as
  soon as `μ` does. For `Γ` the Galois group of an extension `L/K` and `μ` factoring through
  `Gal(E/K)` for a finite normal subextension `E`, the splitting field, the dual action factors
  through `Gal(E/K)` too, has finite image and has open kernel.
* Dualizing is functorial: it is compatible with restriction along homomorphisms `Γ' →* Γ` and with
  transport along equivalences of root pairings, and dualizing twice gives back `μ`.

All statements hold for root pairings over an arbitrary commutative ring and an arbitrary group
`Γ`, except those about splitting fields; those not about the kernel or the image only need `Γ` to
be a monoid.

## Main definitions

* `RootPairing.dualGaloisAction`: the dual action `Γ →* P.flip.Aut` of an action `Γ →* P.Aut`.
* `RootPairing.Base.basedAutFlip`: the isomorphism of the automorphism groups of a based root
  pairing and of its dual.

## Main results

* `RootPairing.indexEquiv_dualGaloisAction`, `RootPairing.weightEquiv_dualGaloisAction` and
  `RootPairing.toLinearMap_weightEquiv_dualGaloisAction`: the dual action on roots and on weights,
  and its contragredience.
* `RootPairing.dualGaloisAction_preserves_dualBase`: the dual of a base-preserving action preserves
  the dual base.
* `RootPairing.dualGaloisAction_finite`: the dual of an action with finite image has finite image.
* `RootPairing.dualGaloisAction_eq_one_iff`: the dual action is trivial exactly when the action is.
* `RootPairing.dualGaloisAction_autCongr`: the dual of a transported action is the transported dual
  action.
* `RootPairing.finite_range_dualGaloisAction_of_splittingField` and
  `RootPairing.isOpen_ker_dualGaloisAction_of_splittingField`: finiteness of the image and openness
  of the kernel for an action factoring through a finite normal splitting field.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
-/

public section

namespace RootPairing

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

/-! ### Based automorphisms of the dual -/

namespace Base

variable {b : P.Base}

/-- An automorphism `f` preserves a base exactly when `autFlip P f` preserves the dual base. -/
theorem autFlip_mem_basedAut_flip_iff {f : P.Aut} :
    Equiv.autFlip P f ∈ b.flip.basedAut ↔ f ∈ b.basedAut := by
  simp only [mem_basedAut_iff, Equiv.indexEquiv_autFlip, flip_support]

variable (b) in
/-- The based automorphisms of the dual base are the images under `RootPairing.Equiv.autFlip` of
the based automorphisms of the base. -/
theorem map_autFlip_basedAut :
    b.basedAut.map (Equiv.autFlip P).toMonoidHom = b.flip.basedAut := by
  ext g
  obtain ⟨f, rfl⟩ := (Equiv.autFlip P).surjective g
  rw [autFlip_mem_basedAut_flip_iff]
  exact Subgroup.mem_map_iff_mem (Equiv.autFlip P).injective

variable (b) in
/-- **The automorphism group of a based root pairing is that of its dual**: the restriction of
`RootPairing.Equiv.autFlip` to the automorphisms preserving a base `b` and its dual base
`b.flip`. -/
noncomputable def basedAutFlip : b.basedAut ≃* b.flip.basedAut :=
  ((Equiv.autFlip P).subgroupMap b.basedAut).trans
    (MulEquiv.subgroupCongr b.map_autFlip_basedAut)

/-- The isomorphism of based automorphism groups is `RootPairing.Equiv.autFlip` on the underlying
automorphisms. -/
@[simp]
theorem coe_basedAutFlip_apply (f : b.basedAut) :
    (b.basedAutFlip f : P.flip.Aut) = Equiv.autFlip P f :=
  (rfl)

/-- The inverse of the isomorphism of based automorphism groups is the inverse of
`RootPairing.Equiv.autFlip` on the underlying automorphisms. -/
@[simp]
theorem coe_basedAutFlip_symm_apply (g : b.flip.basedAut) :
    (b.basedAutFlip.symm g : P.Aut) = (Equiv.autFlip P).symm g := by
  rw [MulEquiv.eq_symm_apply, ← coe_basedAutFlip_apply, MulEquiv.apply_symm_apply]

end Base

/-- **`RootPairing.Equiv.autFlip` is natural in the root pairing**: for an equivalence `e : P ≃ Q`,
it carries conjugation by `e` to conjugation by the inverse `P.flip ≃ Q.flip` of `e.flip`. -/
theorem Equiv.autFlip_autCongr (e : P.Equiv Q) (f : P.Aut) :
    Equiv.autFlip Q (e.autCongr f) =
      (Equiv.symm Q.flip P.flip e.flip).autCongr (Equiv.autFlip P f) := by
  have h (g : Q.flip.Equiv P.flip) : Equiv.symm P.flip Q.flip (Equiv.symm Q.flip P.flip g) = g := by
    rw [← id_comp _ _ (Equiv.symm P.flip Q.flip _), ← symm_comp_self g, ← comp_assoc,
      symm_comp_self, comp_id]
  rw [autFlip_apply, autFlip_apply, ← map_inv, autCongr_apply, autCongr_apply, flip_comp,
    flip_comp, flip_symm, comp_assoc, h]

/-! ### The dual action -/

variable {Γ Γ' : Type*} [Monoid Γ] [Monoid Γ'] (μ : Γ →* P.Aut)

/-- **The dual Galois action.** For an action `μ` of a group `Γ`, such as an absolute Galois group,
on a root pairing `P`, this is the action `autFlip ∘ μ` of `Γ` on the dual root pairing `P.flip`.
Each `σ : Γ` acts on the coweight space of `P`, the weight space of `P.flip`, by the inverse
transpose of its action on the weight space (`RootPairing.weightEquiv_dualGaloisAction`). -/
noncomputable def dualGaloisAction : Γ →* P.flip.Aut :=
  (Equiv.autFlip P).toMonoidHom.comp μ

/-- The dual action of `σ` is the image of its action under `RootPairing.Equiv.autFlip`. -/
theorem dualGaloisAction_apply (σ : Γ) : dualGaloisAction μ σ = Equiv.autFlip P (μ σ) :=
  (rfl)

/-- The dual action permutes the coroots as the action permutes the roots. -/
@[simp]
theorem indexEquiv_dualGaloisAction (σ : Γ) :
    (dualGaloisAction μ σ).indexEquiv = (μ σ).indexEquiv := by
  rw [dualGaloisAction_apply, Equiv.indexEquiv_autFlip]

/-- The dual action on the coweight space is the inverse transpose of the action on the weight
space. -/
@[simp]
theorem weightEquiv_dualGaloisAction (σ : Γ) :
    (dualGaloisAction μ σ).weightEquiv = (μ σ).coweightEquiv.symm := by
  rw [dualGaloisAction_apply, Equiv.weightEquiv_autFlip]

/-- The coweight-space map of the dual action is the inverse of the action on the weight space. -/
@[simp]
theorem coweightEquiv_dualGaloisAction (σ : Γ) :
    (dualGaloisAction μ σ).coweightEquiv = (μ σ).weightEquiv.symm := by
  rw [dualGaloisAction_apply, Equiv.coweightEquiv_autFlip]

/-- **The dual action is contragredient to the action**: `⟨σ x, σ y⟩ = ⟨x, y⟩` for a weight `x` and
a coweight `y`. -/
theorem toLinearMap_weightEquiv_dualGaloisAction (σ : Γ) (x : M) (y : N) :
    P.toLinearMap ((μ σ).weightEquiv x) ((dualGaloisAction μ σ).weightEquiv y) =
      P.toLinearMap x y := by
  rw [dualGaloisAction_apply, Equiv.toLinearMap_weightEquiv_autFlip]

/-- Dualizing an action twice gives back the action. -/
@[simp]
theorem dualGaloisAction_dualGaloisAction :
    dualGaloisAction (P := P.flip) (dualGaloisAction μ) = μ := by
  refine MonoidHom.ext fun σ ↦ ?_
  rw [dualGaloisAction_apply, dualGaloisAction_apply, Equiv.autFlip_apply, Equiv.autFlip_apply,
    ← Equiv.flip_inv, inv_inv]
  exact Equiv.flip_flip _

/-! ### Preservation of the dual base -/

/-- `σ` preserves the dual base under the dual action exactly when it preserves the base. -/
theorem dualGaloisAction_mem_basedAut_flip_iff {b : P.Base} {σ : Γ} :
    dualGaloisAction μ σ ∈ b.flip.basedAut ↔ μ σ ∈ b.basedAut := by
  rw [dualGaloisAction_apply, Base.autFlip_mem_basedAut_flip_iff]

variable {μ}

/-- **The dual of a base-preserving action preserves the dual base.** -/
theorem dualGaloisAction_preserves_dualBase {b : P.Base} (h : ∀ σ, μ σ ∈ b.basedAut) (σ : Γ) :
    dualGaloisAction μ σ ∈ b.flip.basedAut :=
  (dualGaloisAction_mem_basedAut_flip_iff μ).mpr (h σ)

/-- The dual of a base-preserving action fixes the dual base. -/
theorem flip_map_dualGaloisAction {b : P.Base} (h : ∀ σ, μ σ ∈ b.basedAut) (σ : Γ) :
    b.flip.map (dualGaloisAction μ σ) = b.flip :=
  Base.map_eq_of_mem_basedAut (dualGaloisAction_preserves_dualBase h σ)

/-- The dual of the trivial action, the Galois action for a split group or an inner form of one, is
trivial. -/
@[simp]
theorem dualGaloisAction_one : dualGaloisAction (1 : Γ →* P.Aut) = 1 :=
  MonoidHom.comp_one _

variable (μ)

/-! ### The kernel and the image -/

section Group

variable {Γ : Type*} [Group Γ] (μ : Γ →* P.Aut)

/-- The dual action has the same kernel as the action. -/
@[simp]
theorem ker_dualGaloisAction : (dualGaloisAction μ).ker = μ.ker :=
  MonoidHom.ker_mulEquiv_comp μ (Equiv.autFlip P)

/-- The image of the dual action is the image of the action under `RootPairing.Equiv.autFlip`. -/
theorem range_dualGaloisAction :
    (dualGaloisAction μ).range = μ.range.map (Equiv.autFlip P).toMonoidHom :=
  MonoidHom.range_comp _ _

/-- The image of the dual action is finite exactly when the image of the action is. -/
theorem finite_range_dualGaloisAction_iff :
    Finite (dualGaloisAction μ).range ↔ Finite μ.range := by
  rw [range_dualGaloisAction]
  exact ((Equiv.autFlip P).subgroupMap μ.range).toEquiv.finite_iff.symm

/-- **The dual of an action with finite image has finite image.** -/
theorem dualGaloisAction_finite [Finite μ.range] : Finite (dualGaloisAction μ).range :=
  (finite_range_dualGaloisAction_iff μ).mpr ‹_›

/-- The dual action is trivial exactly when the action is. -/
@[simp]
theorem dualGaloisAction_eq_one_iff : dualGaloisAction μ = 1 ↔ μ = 1 := by
  rw [← MonoidHom.ker_eq_top_iff, ker_dualGaloisAction, MonoidHom.ker_eq_top_iff]

end Group

/-! ### Functoriality -/

/-- Dualizing commutes with restricting an action along a group homomorphism. In particular the
dual of an action which factors through a quotient of `Γ` factors through the same quotient. -/
theorem dualGaloisAction_comp (f : Γ' →* Γ) :
    dualGaloisAction (μ.comp f) = (dualGaloisAction μ).comp f :=
  (rfl)

/-- **Dualizing commutes with transport of structure**: the dual of the action transported along an
equivalence `e : P ≃ Q` is the dual action transported along the inverse of `e.flip`. For an
automorphism `e`, this says that conjugate actions have conjugate duals. -/
theorem dualGaloisAction_autCongr (e : P.Equiv Q) :
    dualGaloisAction (e.autCongr.toMonoidHom.comp μ) =
      (Equiv.symm Q.flip P.flip e.flip).autCongr.toMonoidHom.comp (dualGaloisAction μ) :=
  MonoidHom.ext fun σ ↦ Equiv.autFlip_autCongr e (μ σ)

/-! ### Actions with a finite splitting field -/

section SplittingField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
  [Normal K E] (ν : Gal(E/K) →* P.Aut)

/-- The dual of a Galois action which factors through `Gal(E/K)`, for a splitting field `E`,
factors through `Gal(E/K)` by the dual action. -/
theorem dualGaloisAction_comp_restrictNormalHom :
    dualGaloisAction (ν.comp (AlgEquiv.restrictNormalHom (K₁ := L) E)) =
      (dualGaloisAction ν).comp (AlgEquiv.restrictNormalHom E) :=
  dualGaloisAction_comp ν _

variable [FiniteDimensional K E] {E ν} {μ : Gal(L/K) →* P.Aut}

/-- The dual of a Galois action with a finite splitting field `E` has finite image. -/
theorem finite_range_dualGaloisAction_of_splittingField
    (h : μ = ν.comp (AlgEquiv.restrictNormalHom E)) : Finite (dualGaloisAction μ).range := by
  rw [h, dualGaloisAction_comp]
  exact Finite.Set.subset (Set.range (dualGaloisAction ν))
    (Set.range_comp_subset_range (AlgEquiv.restrictNormalHom E) (dualGaloisAction ν))

/-- The dual of a Galois action with a finite splitting field `E` has open kernel. -/
theorem isOpen_ker_dualGaloisAction_of_splittingField
    (h : μ = ν.comp (AlgEquiv.restrictNormalHom E)) :
    IsOpen ((dualGaloisAction μ).ker : Set Gal(L/K)) := by
  refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) ?_ E.fixingSubgroup_isOpen
  rw [ker_dualGaloisAction, h, ← IntermediateField.restrictNormalHom_ker]
  intro σ hσ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hσ, map_one]

end SplittingField

end RootPairing
