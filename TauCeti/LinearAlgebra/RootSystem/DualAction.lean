/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Flip
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.Algebra.Group.Subgroup.Finite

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
  soon as `μ` does; if `μ` factors through a finite group, such as the Galois group of a finite
  splitting field, the dual action has finite image. Openness of the kernel for Galois groups is in
  `TauCeti.LinearAlgebra.RootSystem.DualAction.Galois`.
* Dualizing is functorial: it is compatible with restriction along homomorphisms `Γ' →* Γ` and with
  transport along equivalences of root pairings (`RootPairing.Equiv.autFlip_autCongr`), and
  dualizing twice gives back `μ`.

The statements hold for root pairings over an arbitrary commutative ring, with two exceptions. The
one on dominance of coweights (`RootPairing.Base.coweightEquiv_apply_mem_dominantChamber_flip_iff`)
needs a preorder on the ring. The one on `2ρ^∨`
(`RootPairing.Base.coweightEquiv_symm_twoWeylVector_flip`) needs characteristic zero and finitely
many roots. The group `Γ` is arbitrary, and the statements not about the kernel or the image only
need `Γ` to be a monoid.

## Main definitions

* `RootPairing.dualGaloisAction`: the dual action `Γ →* P.flip.Aut` of an action `Γ →* P.Aut`.
* `RootPairing.dualGaloisRepresentation`: the dual action as a representation of `Γ` on the coweight
  space.
* `RootPairing.Base.basedAutFlip`: the isomorphism of the automorphism groups of a based root
  pairing and of its dual.

## Main results

* `RootPairing.toLinearMap_weightRepresentation_dualGaloisRepresentation`: the action on
  weights from `RootPairing.weightRepresentation` and the dual action preserve the pairing.
* `RootPairing.Base.coweightEquiv_apply_mem_dominantChamber_flip_iff`: a based automorphism
  preserves dominance of coweights.
* `RootPairing.Base.coweightEquiv_symm_twoWeylVector_flip`: a based automorphism fixes the sum
  `2ρ^∨` of the positive coroots.
* `RootPairing.dualGaloisAction_apply`: the dual action of `σ` is `RootPairing.Equiv.autFlip`
  applied to its action, so the `RootPairing.Equiv.autFlip` lemmas, such as
  `RootPairing.Equiv.weightEquiv_autFlip` and `RootPairing.Equiv.toLinearMap_weightEquiv_autFlip`,
  describe it on roots and on weights, and its contragredience.
* `RootPairing.dualGaloisRepresentation_apply_eq_coweightEquiv_symm`: `σ` acts on the coweight space
  by the inverse of its coweight action.
* `RootPairing.Hom.coweightMap_dualGaloisRepresentation`: a morphism which intertwines two actions
  on weights intertwines the coweight representations.
* `RootPairing.dualGaloisRepresentation_coroot`: the coweight representation permutes the coroots as
  the action permutes the roots.
* `RootPairing.Base.dualGaloisRepresentation_coroot_basedAutSupportPerm`: for an action by based
  automorphisms, it permutes the simple coroots as the action permutes the simple roots.
* `RootPairing.dualGaloisAction_preserves_dualBase`: the dual of a base-preserving action preserves
  the dual base.
* `RootPairing.dualGaloisAction_finite`: the dual of an action with finite image has finite image.
* `RootPairing.finite_range_dualGaloisAction_of_eq_comp`: the dual of an action factoring through a
  finite group has finite image.
* `RootPairing.dualGaloisAction_eq_one_iff`: the dual action is trivial exactly when the action is.
* `RootPairing.dualGaloisAction_autCongr`: the dual of a transported action is the transported dual
  action.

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

/-- **A based automorphism `σ` preserves dominance of coweights**: `σ⁻¹ x`, the image of `x` under
`σ.coweightEquiv`, is dominant exactly when `x` is. -/
theorem coweightEquiv_apply_mem_dominantChamber_flip_iff [Preorder R] {σ : P.Aut}
    (hσ : σ ∈ b.basedAut) {x : N} :
    σ.coweightEquiv x ∈ dominantChamber P.flip b.flip ↔ x ∈ dominantChamber P.flip b.flip := by
  -- The based automorphism of `P.flip` given by `σ` carries `σ⁻¹ x` to `x`.
  rw [← smul_mem_dominantChamber_iff_of_mem_basedAut (autFlip_mem_basedAut_flip_iff.mpr hσ),
    Equiv.autFlip_smul_coweight, LinearEquiv.symm_apply_apply]

/-- **A based automorphism fixes `2ρ^∨`**, the sum of the positive coroots. This is
`RootPairing.Base.smul_twoWeylVector_of_mem_basedAut` for the dual pairing. -/
theorem coweightEquiv_symm_twoWeylVector_flip [CharZero R] [Finite ι] {σ : P.Aut}
    (hσ : σ ∈ b.basedAut) :
    σ.coweightEquiv.symm (TauCeti.twoWeylVector P.flip b.flip) =
      TauCeti.twoWeylVector P.flip b.flip := by
  rw [← Equiv.autFlip_smul_coweight,
    smul_twoWeylVector_of_mem_basedAut (autFlip_mem_basedAut_flip_iff.mpr hσ)]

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

/-- The based automorphism of the dual corresponding to `f` acts on the coweight space `N` by the
inverse of the coweight action of `f`. -/
@[simp]
theorem basedAutFlip_smul (f : b.basedAut) (y : N) :
    b.basedAutFlip f • y = (f : P.Aut).coweightEquiv.symm y :=
  Equiv.autFlip_smul_coweight (f : P.Aut) y

end Base

/-! ### The dual action -/

variable {Γ Γ' : Type*} [Monoid Γ] [Monoid Γ'] (μ : Γ →* P.Aut)

/-- **The dual Galois action.** For an action `μ` of a group `Γ`, such as an absolute Galois group,
on a root pairing `P`, this is the action `autFlip ∘ μ` of `Γ` on the dual root pairing `P.flip`.
Each `σ : Γ` acts on the coweight space of `P`, the weight space of `P.flip`, by the inverse
transpose of its action on the weight space (`RootPairing.Equiv.weightEquiv_autFlip`). -/
noncomputable def dualGaloisAction : Γ →* P.flip.Aut :=
  (Equiv.autFlip P).toMonoidHom.comp μ

/-- The dual action of `σ` is the image of its action under `RootPairing.Equiv.autFlip`. With
this lemma, `simp` reduces the dual action to the `RootPairing.Equiv.autFlip` API, for instance
`RootPairing.Equiv.autFlip_smul_coweight` and `RootPairing.Equiv.toLinearMap_weightEquiv_autFlip`.
-/
@[simp]
theorem dualGaloisAction_apply (σ : Γ) : dualGaloisAction μ σ = Equiv.autFlip P (μ σ) :=
  (rfl)

/-- Dualizing an action twice gives back the action. -/
@[simp]
theorem dualGaloisAction_dualGaloisAction :
    dualGaloisAction (P := P.flip) (dualGaloisAction μ) = μ := by
  refine MonoidHom.ext fun σ ↦ ?_
  rw [dualGaloisAction_apply, dualGaloisAction_apply, Equiv.autFlip_apply, Equiv.autFlip_apply,
    ← Equiv.flip_inv, inv_inv]
  exact Equiv.flip_flip _

/-- Dualizing commutes with restricting an action along a group homomorphism. In particular the
dual of an action which factors through a quotient of `Γ` factors through the same quotient. -/
@[simp]
theorem dualGaloisAction_comp (f : Γ' →* Γ) :
    dualGaloisAction (μ.comp f) = (dualGaloisAction μ).comp f :=
  (rfl)

/-! ### The representations on the weight and coweight spaces -/

section Representation

variable (P)

/-- **The representation on the coweight space** `N` attached to an action `μ` of `Γ` on a root
pairing: `σ` acts by the inverse transpose of its action on weights. For a reductive group it is
the Galois action on the cocharacter lattice of the based root datum. -/
noncomputable def dualGaloisRepresentation : Representation R Γ N :=
  P.flip.weightRepresentation (dualGaloisAction μ)

/-- The weight representation of the dual action on `P.flip` equals the coweight
representation of the original action on `P`. -/
theorem weightRepresentation_dualGaloisAction :
    P.flip.weightRepresentation (dualGaloisAction μ) = P.dualGaloisRepresentation μ :=
  (rfl)

/-- The coweight representation acts through the dual action. -/
@[simp]
theorem dualGaloisRepresentation_apply (σ : Γ) (y : N) :
    P.dualGaloisRepresentation μ σ y = dualGaloisAction μ σ • y := by
  rw [← weightRepresentation_dualGaloisAction, weightRepresentation_apply]

/-- The pairing is invariant under simultaneous transport of weights and coweights. -/
@[simp↓]
theorem toLinearMap_weightRepresentation_dualGaloisRepresentation (σ : Γ) (x : M) (y : N) :
    P.toLinearMap (P.weightRepresentation μ σ x) (P.dualGaloisRepresentation μ σ y) =
      P.toLinearMap x y := by
  rw [weightRepresentation_apply, dualGaloisRepresentation_apply, dualGaloisAction_apply,
    ← Equiv.weightHom_apply_eq_smul, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply,
    Equiv.weightHom_apply, Equiv.toLinearMap_weightEquiv_autFlip]

/-- The coweight representation acts by the inverse of the coweight action of `μ σ`. The `simp`
lemmas for `RootPairing.dualGaloisRepresentation`, `RootPairing.dualGaloisAction` and
`RootPairing.Equiv.autFlip` already prove this, so it is not a `simp` lemma. -/
theorem dualGaloisRepresentation_apply_eq_coweightEquiv_symm (σ : Γ) (y : N) :
    P.dualGaloisRepresentation μ σ y = (μ σ).coweightEquiv.symm y := by
  rw [dualGaloisRepresentation_apply, dualGaloisAction_apply, Equiv.autFlip_smul_coweight]

/-- The coweight representation permutes the coroots as the action permutes the roots. -/
theorem dualGaloisRepresentation_coroot (σ : Γ) (i : ι) :
    P.dualGaloisRepresentation μ σ (P.coroot i) = P.coroot ((μ σ).indexEquiv i) := by
  -- The roots of the flipped pairing are the original coroots.
  have h := P.flip.weightRepresentation_root (dualGaloisAction μ) σ i
  rw [weightRepresentation_dualGaloisAction, dualGaloisAction_apply, Equiv.indexEquiv_autFlip] at h
  exact h

variable {P} in
/-- The coweight representation of an action by based automorphisms permutes the simple coroots as
the action permutes the simple roots. -/
theorem Base.dualGaloisRepresentation_coroot_basedAutSupportPerm (b : P.Base) (μ : Γ →* b.basedAut)
    (σ : Γ) (j : b.support) :
    P.dualGaloisRepresentation (b.basedAut.subtype.comp μ) σ (P.coroot j) =
      P.coroot (b.basedAutSupportPerm (μ σ) j) := by
  rw [dualGaloisRepresentation_coroot, coe_basedAutSupportPerm_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply]

/-- The coweight representation preserves the set of coroots. -/
theorem mapsTo_dualGaloisRepresentation_range_coroot (σ : Γ) :
    Set.MapsTo (P.dualGaloisRepresentation μ σ) (Set.range P.coroot) (Set.range P.coroot) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, (P.dualGaloisRepresentation_coroot μ σ i).symm⟩

/-- The coweight representation of an action restricted along `f` is the restricted
representation. -/
@[simp]
theorem dualGaloisRepresentation_comp (f : Γ' →* Γ) :
    P.dualGaloisRepresentation (μ.comp f) = (P.dualGaloisRepresentation μ).comp f := by
  rw [← weightRepresentation_dualGaloisAction, dualGaloisAction_comp, weightRepresentation_comp,
    weightRepresentation_dualGaloisAction]

/-- The coweight representation of the trivial action is trivial. -/
instance isTrivial_dualGaloisRepresentation_one :
    (P.dualGaloisRepresentation (1 : Γ →* P.Aut)).IsTrivial where
  out σ := LinearMap.ext fun y ↦ by simp

variable {P} in
/-- **The coweight map of a morphism which intertwines two actions on weights intertwines the
coweight representations.** -/
theorem Hom.coweightMap_dualGaloisRepresentation (f : P.Hom Q) {μ : Γ →* P.Aut} {ν : Γ →* Q.Aut}
    {σ : Γ} (h : ∀ x, f.weightMap (μ σ • x) = ν σ • f.weightMap x) (y : N₂) :
    f.coweightMap (Q.dualGaloisRepresentation ν σ y) =
      P.dualGaloisRepresentation μ σ (f.coweightMap y) := by
  have hf (x : M) (y : N₂) : P.toLinearMap x (f.coweightMap y) = Q.toLinearMap (f.weightMap x) y :=
    (LinearMap.congr_fun (f.weight_coweight_transpose_apply P Q y) x).symm
  refine P.flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := MulAction.surjective (μ σ) x
  simp only [LinearMap.toPerfPair_apply, flip_toLinearMap, LinearMap.flip_apply]
  rw [hf, h, ← weightRepresentation_apply, ← weightRepresentation_apply,
    toLinearMap_weightRepresentation_dualGaloisRepresentation,
    toLinearMap_weightRepresentation_dualGaloisRepresentation, hf]

end Representation

/-! ### Preservation of the dual base -/

variable {μ}

/-- **The dual of a base-preserving action preserves the dual base.** -/
theorem dualGaloisAction_preserves_dualBase {b : P.Base} (h : ∀ σ, μ σ ∈ b.basedAut) (σ : Γ) :
    dualGaloisAction μ σ ∈ b.flip.basedAut :=
  Base.autFlip_mem_basedAut_flip_iff.mpr (h σ)

/-- The dual of a base-preserving action fixes the dual base. -/
theorem flip_map_dualGaloisAction {b : P.Base} (h : ∀ σ, μ σ ∈ b.basedAut) (σ : Γ) :
    b.flip.map (dualGaloisAction μ σ) = b.flip :=
  Base.map_eq_of_mem_basedAut (dualGaloisAction_preserves_dualBase h σ)

/-- The dual of the trivial action is trivial. -/
@[simp]
theorem dualGaloisAction_one : dualGaloisAction (1 : Γ →* P.Aut) = 1 :=
  MonoidHom.comp_one _

variable (μ)

/-- The dual action is trivial exactly when the action is. -/
@[simp]
theorem dualGaloisAction_eq_one_iff : dualGaloisAction μ = 1 ↔ μ = 1 := by
  simp only [MonoidHom.ext_iff, dualGaloisAction_apply, one_apply,
    MulEquiv.map_eq_one_iff]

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
instance dualGaloisAction_finite [Finite μ.range] : Finite (dualGaloisAction μ).range :=
  (finite_range_dualGaloisAction_iff μ).mpr ‹_›

variable {μ} in
/-- The dual of an action which factors through a finite group, such as the Galois group of a
finite splitting field, has finite image. -/
theorem finite_range_dualGaloisAction_of_eq_comp {H : Type*} [Group H] [Finite H] {f : Γ →* H}
    {ν : H →* P.Aut} (h : μ = ν.comp f) : Finite (dualGaloisAction μ).range :=
  (finite_range_dualGaloisAction_iff μ).mpr (h ▸ MonoidHom.finite_range_comp f ν)

end Group

/-! ### Functoriality -/

/-- **Dualizing commutes with transport of structure**: the dual of the action transported along an
equivalence `e : P ≃ Q` is the dual action transported along the inverse of `e.flip`. For an
automorphism `e`, this says that conjugate actions have conjugate duals. -/
theorem dualGaloisAction_autCongr (e : P.Equiv Q) :
    dualGaloisAction (e.autCongr.toMonoidHom.comp μ) =
      (Equiv.symm Q.flip P.flip e.flip).autCongr.toMonoidHom.comp (dualGaloisAction μ) :=
  MonoidHom.ext fun σ ↦ Equiv.autFlip_autCongr e (μ σ)

end RootPairing
