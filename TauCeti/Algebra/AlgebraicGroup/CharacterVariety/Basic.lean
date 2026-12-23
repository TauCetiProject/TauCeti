/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.ReductiveHom
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# Character varieties

Let `A` be a commutative Hopf algebra over a field `k` and let `G` be a subgroup of the group of
`k`-points of `Spec A`. The *character variety* `TauCeti.CharacterVariety Γ G` of a group `Γ` with
values in `G` is the set of reductive homomorphisms `Γ →* G` (`TauCeti.IsReductiveRep`) modulo
conjugation by `G`.

If `k` is a topological field, `CharacterVariety Γ G` has the quotient topology of the topology of
pointwise convergence on the reductive homomorphisms, where `G` has the topology of its
`k`-points (`TauCeti.PointTopology`). The quotient map is open
(`TauCeti.CharacterVariety.isOpenQuotientMap_mk`), and continuous conjugation-invariant maps on
the reductive homomorphisms are the same as continuous maps on `CharacterVariety Γ G`
(`TauCeti.CharacterVariety.liftEquiv`).

A surjection `Γ' →* Γ` induces a continuous injection
`TauCeti.CharacterVariety.pullback : CharacterVariety Γ G → CharacterVariety Γ' G`, and an
isomorphism induces the homeomorphism `TauCeti.CharacterVariety.congr`. For a commutative affine
group `Spec A`, such as a torus, conjugation is trivial and every homomorphism is reductive, so
`CharacterVariety Γ G` is the space `Γ →* G` itself
(`TauCeti.CharacterVariety.homeomorphOfIsCocomm`).

## Main declarations

* `TauCeti.CharacterVariety Γ G`: the character variety, with its quotient topology.
* `TauCeti.CharacterVariety.mk`: the class of a reductive homomorphism.
* `TauCeti.CharacterVariety.mk_eq_mk_iff`: two classes agree exactly when the homomorphisms are
  conjugate.
* `TauCeti.CharacterVariety.isOpenQuotientMap_mk`: the quotient map is open.
* `TauCeti.CharacterVariety.lift`, `TauCeti.CharacterVariety.liftEquiv`: the universal property.
* `TauCeti.CharacterVariety.toConjugacyClass`: the inclusion in the set of all conjugacy classes.
* `TauCeti.CharacterVariety.pullback`, `TauCeti.CharacterVariety.congr`: functoriality in `Γ`.
* `TauCeti.CharacterVariety.homeomorphOfIsCocomm`: the case of a commutative group.

## References

* S. Bradlow, B. Collier, O. García-Prada, P. Gothen, A. Oliveira, *A general Cayley
  correspondence and higher Teichmüller spaces*, Ann. of Math. 200 (2024); arXiv:2101.09377v2,
  Definition 8.1 (the character variety as reductive homomorphisms modulo conjugation, with the
  quotient topology).
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the topology of `Hom(π, G)/G`).
-/

public section

noncomputable section

open Topology
open scoped TauCeti.PointTopology TauCeti.PointwiseTopology

namespace TauCeti

variable {k A Γ Γ' Γ'' : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
variable [Group Γ] [Group Γ'] [Group Γ'']
variable {G : Subgroup (WithConv (A →ₐ[k] k))}

variable (Γ G) in
/-- The **character variety** of a group `Γ` with values in a subgroup `G` of the points of an
affine group: the reductive homomorphisms `Γ →* G` modulo conjugation by `G`. -/
def CharacterVariety : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (reductiveHoms Γ G)

namespace CharacterVariety

/-- The class of a reductive homomorphism in the character variety. -/
def mk (ρ : reductiveHoms Γ G) : CharacterVariety Γ G :=
  Quotient.mk (MulAction.orbitRel (ConjAct G) (reductiveHoms Γ G)) ρ

theorem mk_surjective : Function.Surjective (mk : reductiveHoms Γ G → CharacterVariety Γ G) :=
  Quotient.mk_surjective

/-- To prove a statement for all points of the character variety, prove it for the classes of
reductive homomorphisms. -/
@[elab_as_elim, induction_eliminator]
protected theorem ind {P : CharacterVariety Γ G → Prop} (h : ∀ ρ, P (mk ρ)) (x) : P x :=
  Quotient.ind h x

/-- Two reductive homomorphisms have the same class exactly when they are conjugate by an element
of `G`. -/
theorem mk_eq_mk_iff {ρ σ : reductiveHoms Γ G} :
    mk ρ = mk σ ↔ ∃ g : G, (ρ : Γ →* G) = (MulAut.conj g).toMonoidHom.comp σ := by
  refine (Quotient.eq (r := MulAction.orbitRel (ConjAct G) (reductiveHoms Γ G))).trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨ConjAct.ofConjAct g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨ConjAct.toConjAct g, ?_⟩⟩
  · rw [← hg, SubMulAction.val_smul, MonoidHom.conjAct_smul_def]
  · rw [Subtype.ext_iff, hg, SubMulAction.val_smul, MonoidHom.conjAct_smul_def,
      ConjAct.ofConjAct_toConjAct]

/-- Conjugate reductive homomorphisms have the same class. -/
@[simp]
theorem mk_smul (g : ConjAct G) (ρ : reductiveHoms Γ G) : mk (g • ρ) = mk ρ :=
  Quotient.sound ⟨g, rfl⟩

/-! ### Maps out of the character variety -/

section Lift

variable {X : Type*}

/-- A conjugation-invariant function on the reductive homomorphisms, as a function on the
character variety. -/
def lift (f : reductiveHoms Γ G → X) (hf : ∀ (g : ConjAct G) ρ, f (g • ρ) = f ρ) :
    CharacterVariety Γ G → X :=
  Quotient.lift f fun _ σ ⟨g, h⟩ ↦ h ▸ hf g σ

@[simp]
theorem lift_mk (f : reductiveHoms Γ G → X) (hf : ∀ (g : ConjAct G) ρ, f (g • ρ) = f ρ)
    (ρ : reductiveHoms Γ G) : lift f hf (mk ρ) = f ρ :=
  (rfl)

/-- Functions on the character variety agree if they agree on classes. -/
protected theorem funext {f g : CharacterVariety Γ G → X} (h : ∀ ρ, f (mk ρ) = g (mk ρ)) :
    f = g :=
  mk_surjective.injective_comp_right (funext h)

/-- A function on the reductive homomorphisms is constant on the fibres of the quotient map exactly
when it is invariant under conjugation. -/
theorem factorsThrough_mk_iff {f : reductiveHoms Γ G → X} :
    Function.FactorsThrough f (mk : reductiveHoms Γ G → CharacterVariety Γ G) ↔
      ∀ (g : ConjAct G) ρ, f (g • ρ) = f ρ :=
  ⟨fun h g ρ ↦ h (mk_smul g ρ), fun hf ρ σ h ↦ by
    simpa only [lift_mk] using congrArg (lift f hf) h⟩

end Lift

/-! ### The inclusion in the set of conjugacy classes -/

/-- The character variety is a subset of the set of all conjugacy classes of homomorphisms
`Γ →* G`. -/
def toConjugacyClass : CharacterVariety Γ G → MonoidHom.ConjugacyClass Γ G :=
  lift (fun ρ ↦ (ρ : Γ →* G).conjugacyClass) fun g ρ ↦
    MonoidHom.conjugacyClass_eq_iff.2 ⟨ConjAct.ofConjAct g, by
      rw [SubMulAction.val_smul, MonoidHom.conjAct_smul_def]⟩

@[simp]
theorem toConjugacyClass_mk (ρ : reductiveHoms Γ G) :
    toConjugacyClass (mk ρ) = (ρ : Γ →* G).conjugacyClass :=
  (rfl)

theorem toConjugacyClass_injective :
    Function.Injective (toConjugacyClass : CharacterVariety Γ G → _) := by
  intro x y h
  induction x with | _ ρ
  induction y with | _ σ
  rwa [toConjugacyClass_mk, toConjugacyClass_mk, MonoidHom.conjugacyClass_eq_iff,
    ← mk_eq_mk_iff] at h

/-- A conjugacy class lies in the character variety exactly when its members are reductive. -/
theorem conjugacyClass_mem_range_toConjugacyClass {ρ : Γ →* G} :
    ρ.conjugacyClass ∈ Set.range (toConjugacyClass : CharacterVariety Γ G → _) ↔
      IsReductiveRep G ρ := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hρ ↦ ⟨mk ⟨ρ, mem_reductiveHoms.2 hρ⟩, toConjugacyClass_mk _⟩⟩
  induction x with | _ σ
  rw [toConjugacyClass_mk, MonoidHom.conjugacyClass_eq_iff] at hx
  obtain ⟨g, hg⟩ := hx
  have h : (σ : Γ →* G) = ConjAct.toConjAct g • ρ := by
    rw [hg, MonoidHom.conjAct_smul_def, ConjAct.ofConjAct_toConjAct]
  rw [← isReductiveRep_conjAct_smul_iff (ConjAct.toConjAct g), ← h]
  exact mem_reductiveHoms.1 σ.property

/-! ### Functoriality in the source group -/

/-- Precomposition with a surjection `f : Γ' →* Γ`, from the reductive homomorphisms on `Γ` to
those on `Γ'`. -/
def reductiveHomsPrecomp (f : Γ' →* Γ) (hf : Function.Surjective f) (ρ : reductiveHoms Γ G) :
    reductiveHoms Γ' G :=
  ⟨(ρ : Γ →* G).comp f, mem_reductiveHoms.2 <|
    (isReductiveRep_comp_iff_of_surjective hf).2 (mem_reductiveHoms.1 ρ.property)⟩

@[simp]
theorem coe_reductiveHomsPrecomp (f : Γ' →* Γ) (hf : Function.Surjective f)
    (ρ : reductiveHoms Γ G) : (reductiveHomsPrecomp f hf ρ : Γ' →* G) = (ρ : Γ →* G).comp f :=
  (rfl)

/-- Precomposition with a surjection `f : Γ' →* Γ`, as a map of character varieties. -/
def pullback (f : Γ' →* Γ) (hf : Function.Surjective f) :
    CharacterVariety Γ G → CharacterVariety Γ' G :=
  lift (fun ρ ↦ mk (reductiveHomsPrecomp f hf ρ)) fun g ρ ↦ mk_smul g (reductiveHomsPrecomp f hf ρ)

@[simp]
theorem pullback_mk (f : Γ' →* Γ) (hf : Function.Surjective f) (ρ : reductiveHoms Γ G) :
    pullback f hf (mk ρ) = mk (reductiveHomsPrecomp f hf ρ) :=
  (rfl)

/-- Pullback along a surjection is the restriction of pullback of conjugacy classes. -/
@[simp]
theorem toConjugacyClass_pullback (f : Γ' →* Γ) (hf : Function.Surjective f)
    (x : CharacterVariety Γ G) :
    toConjugacyClass (pullback f hf x) = (toConjugacyClass x).pullback f := by
  induction x with | _ ρ
  simp

@[simp]
theorem pullback_id (x : CharacterVariety Γ G) :
    pullback (MonoidHom.id Γ) Function.surjective_id x = x :=
  toConjugacyClass_injective <| by simp

/-- Pullback along a composite is successive pullback in the reverse order. -/
theorem pullback_comp (f : Γ' →* Γ) (hf : Function.Surjective f) (g : Γ'' →* Γ')
    (hg : Function.Surjective g) (x : CharacterVariety Γ G) :
    pullback (f.comp g) (hf.comp hg) x = pullback g hg (pullback f hf x) :=
  toConjugacyClass_injective <| by simp [MonoidHom.ConjugacyClass.pullback_comp]

/-- Pullback along a surjection is injective on character varieties. -/
theorem pullback_injective (f : Γ' →* Γ) (hf : Function.Surjective f) :
    Function.Injective (pullback f hf : CharacterVariety Γ G → _) := by
  intro x y h
  induction x with | _ ρ
  induction y with | _ σ
  rw [pullback_mk, pullback_mk, mk_eq_mk_iff] at h
  obtain ⟨g, hg⟩ := h
  exact mk_eq_mk_iff.2 ⟨g, (MonoidHom.cancel_right hf).1 hg⟩

/-! ### The topology -/

section Topology

variable [TopologicalSpace k]

/-- The topology of the character variety: the quotient topology of the topology of pointwise
convergence on the reductive homomorphisms. -/
instance instTopologicalSpace : TopologicalSpace (CharacterVariety Γ G) :=
  inferInstanceAs
    (TopologicalSpace (Quotient (MulAction.orbitRel (ConjAct G) (reductiveHoms Γ G))))

theorem isQuotientMap_mk : IsQuotientMap (mk : reductiveHoms Γ G → CharacterVariety Γ G) :=
  isQuotientMap_quotient_mk' (s := MulAction.orbitRel (ConjAct G) (reductiveHoms Γ G))

@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk : reductiveHoms Γ G → CharacterVariety Γ G) :=
  isQuotientMap_mk.continuous

/-- **The quotient map onto the character variety is open.** -/
theorem isOpenQuotientMap_mk [IsTopologicalSemiring k] :
    IsOpenQuotientMap (mk : reductiveHoms Γ G → CharacterVariety Γ G) :=
  MulAction.isOpenQuotientMap_quotientMk (Γ := ConjAct G) (T := reductiveHoms Γ G)

/-- A map out of the character variety is continuous exactly when it is continuous on the
reductive homomorphisms. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : CharacterVariety Γ G → X} :
    Continuous f ↔ Continuous (f ∘ mk) :=
  isQuotientMap_mk.continuous_iff

@[simp]
theorem continuous_lift_iff {X : Type*} [TopologicalSpace X] {f : reductiveHoms Γ G → X}
    {hf : ∀ (g : ConjAct G) ρ, f (g • ρ) = f ρ} : Continuous (lift f hf) ↔ Continuous f :=
  continuous_iff

variable (Γ G) in
/-- **The universal property of the character variety**: every continuous conjugation-invariant
map on the reductive homomorphisms factors uniquely through a continuous map on the character
variety. -/
def liftEquiv (X : Type*) [TopologicalSpace X] :
    {f : C(reductiveHoms Γ G, X) // ∀ (g : ConjAct G) ρ, f (g • ρ) = f ρ} ≃
      C(CharacterVariety Γ G, X) :=
  (Equiv.subtypeEquivRight fun _ ↦ factorsThrough_mk_iff.symm).trans <|
    IsQuotientMap.liftEquiv (f := ⟨mk, continuous_mk⟩) isQuotientMap_mk

@[simp]
theorem liftEquiv_apply_mk {X : Type*} [TopologicalSpace X]
    (f : {φ : C(reductiveHoms Γ G, X) // ∀ (g : ConjAct G) ρ, φ (g • ρ) = φ ρ})
    (ρ : reductiveHoms Γ G) : liftEquiv Γ G X f (mk ρ) = f.val ρ :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨mk, continuous_mk⟩) isQuotientMap_mk f.val
    (factorsThrough_mk_iff.2 f.property)) ρ

@[simp]
theorem liftEquiv_symm_apply_coe_apply {X : Type*} [TopologicalSpace X]
    (f : C(CharacterVariety Γ G, X)) (ρ : reductiveHoms Γ G) :
    ((liftEquiv Γ G X).symm f).val ρ = f (mk ρ) :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_reductiveHomsPrecomp (f : Γ' →* Γ) (hf : Function.Surjective f) :
    Continuous (reductiveHomsPrecomp f hf : reductiveHoms Γ G → _) :=
  ((MonoidHom.continuous_precomp f).comp continuous_subtypeVal).subtype_mk _

@[continuity, fun_prop]
theorem continuous_pullback (f : Γ' →* Γ) (hf : Function.Surjective f) :
    Continuous (pullback f hf : CharacterVariety Γ G → _) :=
  continuous_lift_iff.2 (continuous_mk.comp (continuous_reductiveHomsPrecomp f hf))

variable (G) in
/-- An isomorphism `e : Γ ≃* Γ'` induces a homeomorphism of character varieties, by precomposition
with `e.symm`. -/
def congr (e : Γ ≃* Γ') : CharacterVariety Γ G ≃ₜ CharacterVariety Γ' G where
  toFun := pullback e.symm.toMonoidHom e.symm.surjective
  invFun := pullback e.toMonoidHom e.surjective
  left_inv x := toConjugacyClass_injective <| by
    rw [toConjugacyClass_pullback e.toMonoidHom e.surjective,
      toConjugacyClass_pullback e.symm.toMonoidHom e.symm.surjective,
      MonoidHom.ConjugacyClass.pullback_pullback_symm]
  right_inv x := toConjugacyClass_injective <| by
    rw [toConjugacyClass_pullback e.symm.toMonoidHom e.symm.surjective,
      toConjugacyClass_pullback e.toMonoidHom e.surjective,
      MonoidHom.ConjugacyClass.pullback_symm_pullback]
  continuous_toFun := continuous_pullback _ _
  continuous_invFun := continuous_pullback _ _

theorem congr_apply (e : Γ ≃* Γ') (x : CharacterVariety Γ G) :
    congr G e x = pullback e.symm.toMonoidHom e.symm.surjective x :=
  (rfl)

@[simp]
theorem congr_mk (e : Γ ≃* Γ') (ρ : reductiveHoms Γ G) :
    congr G e (mk ρ) =
      mk (reductiveHomsPrecomp e.symm.toMonoidHom e.symm.surjective ρ) :=
  (rfl)

@[simp]
theorem congr_symm (e : Γ ≃* Γ') : congr G e.symm = (congr G e).symm :=
  (rfl)

/-- The homeomorphism induced by an isomorphism is the restriction of the bijection it induces on
conjugacy classes. -/
@[simp]
theorem toConjugacyClass_congr (e : Γ ≃* Γ') (x : CharacterVariety Γ G) :
    toConjugacyClass (congr G e x) = MonoidHom.ConjugacyClass.congr e (toConjugacyClass x) := by
  rw [congr_apply, toConjugacyClass_pullback e.symm.toMonoidHom e.symm.surjective,
    MonoidHom.ConjugacyClass.congr_apply]

@[simp]
theorem congr_refl : congr G (MulEquiv.refl Γ) = Homeomorph.refl _ :=
  Homeomorph.ext fun x ↦ toConjugacyClass_injective <| by simp

@[simp]
theorem congr_trans (e : Γ ≃* Γ') (f : Γ' ≃* Γ'') :
    congr G (e.trans f) = (congr G e).trans (congr G f) :=
  Homeomorph.ext fun x ↦ toConjugacyClass_injective <| by simp

/-- An inner automorphism of `Γ` acts trivially on the character variety. -/
@[simp]
theorem congr_conj (γ : Γ) : congr G (MulAut.conj γ) = Homeomorph.refl _ :=
  Homeomorph.ext fun x ↦ toConjugacyClass_injective <| by simp

variable (Γ G) in
/-- **The character variety of a commutative affine group**, such as a torus, is the space of all
homomorphisms: conjugation is trivial and every homomorphism is reductive. -/
def homeomorphOfIsCocomm [Coalgebra.IsCocomm k A] : CharacterVariety Γ G ≃ₜ (Γ →* G) where
  toFun := lift (fun ρ ↦ ρ) fun g ρ ↦ MonoidHom.ext fun γ ↦ by
    simp [MonoidHom.conjAct_smul_def, mul_comm]
  invFun ρ := mk ⟨ρ, mem_reductiveHoms.2 (isReductiveRep_of_isCocomm ρ)⟩
  left_inv x := by
    induction x with | _ ρ
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_lift_iff.2 continuous_subtypeVal
  continuous_invFun := continuous_mk.comp (continuous_id.subtype_mk _)

@[simp]
theorem homeomorphOfIsCocomm_mk [Coalgebra.IsCocomm k A] (ρ : reductiveHoms Γ G) :
    homeomorphOfIsCocomm Γ G (mk ρ) = ρ :=
  (rfl)

@[simp]
theorem homeomorphOfIsCocomm_symm_apply [Coalgebra.IsCocomm k A] (ρ : Γ →* G) :
    (homeomorphOfIsCocomm Γ G).symm ρ =
      mk ⟨ρ, mem_reductiveHoms.2 (isReductiveRep_of_isCocomm ρ)⟩ :=
  (rfl)

end Topology

end CharacterVariety

end TauCeti
