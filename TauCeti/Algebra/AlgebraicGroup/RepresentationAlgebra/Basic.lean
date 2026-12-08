/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.RingTheory.FiniteType.Tensor.Indexed

/-!
# Coordinate algebras of representations of presented groups

For a commutative Hopf algebra `A` over `R`, a representation of a group `Γ` in the
points of `Spec A` over an `R`-algebra `B` is a homomorphism
`Γ →* WithConv (A →ₐ[R] B)`. If `Γ` is presented by finitely many generators, this
functor is represented by `RepresentationAlgebra R A rels`. The algebra is of finite type
whenever the target coordinate algebra is of finite type. The defining ideal equates
the universal evaluation of each relator with the identity of the convolution group.
Consequently the universal property holds over rings with nilpotents as well as fields.

This is the presentation by equations underlying A. S. Sikora, *Character varieties*,
Lemma 26, [arXiv:0902.2589v3](https://arxiv.org/abs/0902.2589v3). We use Mathlib's
`FreeGroup.lift`, `PresentedGroup.toGroup` and the convolution group of algebra maps.
-/

public noncomputable section

open WithConv
open scoped TensorProduct

namespace TauCeti

variable (R A : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A] {ι : Type*}

namespace RepresentationAlgebra

/-- Evaluation of a word at the universal tuple of points of the affine group. The point at
each generator is the inclusion of its coordinate algebra into the indexed tensor product. -/
def word : FreeGroup ι →* WithConv (A →ₐ[R] (⨂[R] _ : ι, A)) := by
  classical
  exact FreeGroup.lift fun i ↦ toConv (PiTensorProduct.singleAlgHom (A := fun _ : ι ↦ A) i)

/-- The universal point evaluated on a generator is the inclusion of its tensor factor. -/
@[simp]
theorem word_of [DecidableEq ι] (i : ι) :
    (word R A (FreeGroup.of i)).ofConv =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : ι ↦ A) i := by
  unfold word
  rw [FreeGroup.lift_apply_of, ofConv_toConv]
  congr 1
  exact Subsingleton.elim _ _

/-- The ideal imposing that each relator evaluates to the identity. -/
def relationsIdeal (rels : Set (FreeGroup ι)) : Ideal (⨂[R] _ : ι, A) :=
  Ideal.span {x | ∃ w ∈ rels, ∃ a : A,
    x = (word R A w).ofConv a - (1 : WithConv (A →ₐ[R] (⨂[R] _ : ι, A))).ofConv a}

/-- With no relators, the defining ideal is zero. -/
@[simp]
theorem relationsIdeal_empty : relationsIdeal R A (∅ : Set (FreeGroup ι)) = ⊥ := by
  simp [relationsIdeal]

end RepresentationAlgebra

/-- The coordinate algebra formed by imposing the relators on the tuple of generator images.
When the generators form a finite type, this algebra represents the representation functor. -/
abbrev RepresentationAlgebra (rels : Set (FreeGroup ι)) :=
  (⨂[R] _ : ι, A) ⧸ RepresentationAlgebra.relationsIdeal R A rels

namespace RepresentationAlgebra

variable {R A} {rels : Set (FreeGroup ι)}
variable {B C : Type*} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

/-- The quotient map from the tensor product of the generator coordinate algebras. -/
def quotient : (⨂[R] _ : ι, A) →ₐ[R] RepresentationAlgebra R A rels :=
  Ideal.Quotient.mkₐ R (relationsIdeal R A rels)

/-- Generator evaluation on schemes is induced by a surjection of coordinate algebras. -/
theorem quotient_surjective : Function.Surjective (quotient (R := R) (A := A) (rels := rels)) :=
  Ideal.Quotient.mk_surjective

/-- For the free presentation the coordinate algebra is the tensor product of the generator
coordinate algebras. -/
def freeAlgEquiv :
    RepresentationAlgebra R A (∅ : Set (FreeGroup ι)) ≃ₐ[R] (⨂[R] _ : ι, A) :=
  (Ideal.quotientEquivAlgOfEq R (relationsIdeal_empty R A)).trans (AlgEquiv.quotientBot R _)

/-- Under the free presentation comparison, the quotient map is the identity. -/
@[simp]
theorem freeAlgEquiv_quotient (x : ⨂[R] _ : ι, A) :
    freeAlgEquiv (R := R) (A := A) (quotient (R := R) (A := A) (rels := ∅) x) = x := by
  simp [freeAlgEquiv, quotient, Ideal.Quotient.mkₐ]

/-- Postcomposing the universal word evaluation with an algebra map evaluates that word at
the tuple obtained by restricting the algebra map to the generator factors. -/
theorem mapValue_word (f : (⨂[R] _ : ι, A) →ₐ[R] B) :
    (AlgHom.mapValue f).comp (word R A) =
      FreeGroup.lift (fun i ↦ AlgHom.mapValue f (word R A (FreeGroup.of i))) := by
  apply FreeGroup.ext_hom
  intro i
  simp

/-- An algebra map out of the generator tensor product annihilates the defining ideal exactly
when the induced word evaluations send all relators to the identity. -/
theorem relationsIdeal_le_ker_iff (f : (⨂[R] _ : ι, A) →ₐ[R] B) :
    relationsIdeal R A rels ≤ RingHom.ker f.toRingHom ↔
      ∀ w ∈ rels, AlgHom.mapValue f (word R A w) = 1 := by
  rw [relationsIdeal, Ideal.span_le]
  constructor
  · intro h w hw
    apply WithConv.ofConv_injective
    ext a
    have hz := h ⟨w, hw, a, rfl⟩
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_sub, sub_eq_zero, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.convOne_apply, AlgHom.commutes] using (SetLike.mem_coe.mp hz)
  · rintro h _ ⟨w, hw, a, rfl⟩
    have ha := DFunLike.congr_fun (congrArg ofConv (h w hw)) a
    apply SetLike.mem_coe.mpr
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_sub, sub_eq_zero, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.convOne_apply, AlgHom.commutes] using ha

/-- The universal representation over the quotient algebra. -/
def universal : PresentedGroup rels →* WithConv (A →ₐ[R] RepresentationAlgebra R A rels) :=
  PresentedGroup.toGroup (f := fun i ↦ AlgHom.mapValue quotient (word R A (FreeGroup.of i)))
    (by
      intro w hw
      rw [← mapValue_word, MonoidHom.comp_apply]
      exact (relationsIdeal_le_ker_iff (rels := rels)
        (quotient (R := R) (A := A))).mp
        (fun x hx ↦ RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)) w hw)

/-- At a named generator the universal representation is given by its tensor factor followed by
the quotient map. -/
@[simp]
theorem universal_of (i : ι) :
    universal (R := R) (A := A) (rels := rels) (PresentedGroup.of i) =
      AlgHom.mapValue quotient (word R A (FreeGroup.of i)) :=
  PresentedGroup.toGroup.of _

/-- Evaluation of any presented word in the universal representation is its evaluation
in the tensor product followed by the quotient. -/
@[simp]
theorem universal_mk (w : FreeGroup ι) :
    universal (R := R) (A := A) (PresentedGroup.mk rels w) =
      AlgHom.mapValue quotient (word R A w) := by
  have h : (universal (R := R) (A := A)).comp (PresentedGroup.mk rels) =
      (AlgHom.mapValue quotient).comp (word R A) := by
    apply FreeGroup.ext_hom
    exact fun i ↦ universal_of i
  exact DFunLike.congr_fun h w

/-- Specialize the universal representation along an algebra map. -/
def specialize (f : RepresentationAlgebra R A rels →ₐ[R] B) :
    PresentedGroup rels →* WithConv (A →ₐ[R] B) :=
  (AlgHom.mapValue f).comp universal

@[simp]
theorem specialize_apply (f : RepresentationAlgebra R A rels →ₐ[R] B)
    (g : PresentedGroup rels) (a : A) :
    (specialize f g).ofConv a =
      f ((universal (R := R) (A := A) (rels := rels) g).ofConv a) := by
  simp [specialize]

/-- Specialization is natural in the value algebra. -/
theorem specialize_comp (f : RepresentationAlgebra R A rels →ₐ[R] B) (u : B →ₐ[R] C) :
    specialize (u.comp f) = (AlgHom.mapValue u).comp (specialize f) := by
  rw [specialize, AlgHom.mapValue_comp, MonoidHom.comp_assoc, specialize]

variable [Finite ι]

/-- Specialization distinguishes algebra maps because the relator quotient is generated by
the coordinates at the named generators. -/
theorem specialize_injective :
    Function.Injective (specialize (R := R) (A := A) (rels := rels) (B := B)) := by
  classical
  intro f g h
  apply Ideal.Quotient.algHom_ext
  apply PiTensorProduct.algHom_ext
  intro i
  have hi := congrArg (fun ρ ↦ (ρ (PresentedGroup.of i)).ofConv) h
  simpa only [specialize, MonoidHom.comp_apply, universal_of, AlgHom.mapValue_apply,
    ofConv_toConv, word_of, AlgHom.comp_assoc, quotient] using hi

private theorem mapValue_productMap_word (ρ : PresentedGroup rels →* WithConv (A →ₐ[R] B))
    (w : FreeGroup ι) :
    let _ := Fintype.ofFinite ι
    AlgHom.mapValue (PiTensorProduct.productMap fun i ↦ (ρ (PresentedGroup.of i)).ofConv)
      (word R A w) = ρ (PresentedGroup.mk rels w) := by
  classical
  let _ := Fintype.ofFinite ι
  let f := PiTensorProduct.productMap fun i ↦ (ρ (PresentedGroup.of i)).ofConv
  have h : (AlgHom.mapValue f).comp (word R A) = ρ.comp (PresentedGroup.mk rels) := by
    apply FreeGroup.ext_hom
    intro i
    simp [f, PresentedGroup.of]
  exact DFunLike.congr_fun h w

/-- The algebra map determined by a representation, obtained by evaluating coordinates
at its generator images. -/
def lift (ρ : PresentedGroup rels →* WithConv (A →ₐ[R] B)) :
    RepresentationAlgebra R A rels →ₐ[R] B :=
  let _ := Fintype.ofFinite ι
  let f := PiTensorProduct.productMap fun i ↦ (ρ (PresentedGroup.of i)).ofConv
  Ideal.Quotient.liftₐ _ f <| by
    have h := (relationsIdeal_le_ker_iff (rels := rels) f).mpr fun w hw ↦ by
      rw [mapValue_productMap_word, PresentedGroup.one_of_mem hw, map_one]
    exact fun x hx ↦ RingHom.mem_ker.mp (h hx)

/-- Lifting a representation gives back that representation on specialization. -/
@[simp]
theorem specialize_lift (ρ : PresentedGroup rels →* WithConv (A →ₐ[R] B)) :
    specialize (lift ρ) = ρ := by
  let _ := Fintype.ofFinite ι
  apply PresentedGroup.ext
  intro i
  rw [specialize, MonoidHom.comp_apply, universal_of, ← MonoidHom.comp_apply,
    ← AlgHom.mapValue_comp]
  rw [lift, quotient]
  dsimp only
  rw [Ideal.Quotient.liftₐ_comp]
  exact mapValue_productMap_word ρ (FreeGroup.of i)

/-- Lifting the specialization of an algebra map recovers the map. -/
@[simp]
theorem lift_specialize (f : RepresentationAlgebra R A rels →ₐ[R] B) : lift (specialize f) = f :=
  specialize_injective (specialize_lift _)

/-- The representing equivalence between points of the coordinate algebra and
homomorphisms from the presented group. -/
def pointsEquiv :
    (RepresentationAlgebra R A rels →ₐ[R] B) ≃ (PresentedGroup rels →* WithConv (A →ₐ[R] B)) where
  toFun := specialize
  invFun := lift
  left_inv := lift_specialize
  right_inv := specialize_lift

@[simp]
theorem pointsEquiv_apply (f : RepresentationAlgebra R A rels →ₐ[R] B) :
    pointsEquiv f = specialize f := (rfl)

@[simp]
theorem pointsEquiv_symm_apply (ρ : PresentedGroup rels →* WithConv (A →ₐ[R] B)) :
    pointsEquiv.symm ρ = lift ρ := (rfl)

section Generators

variable {Γ : Type*} [Group Γ] {p : FreeGroup ι →* Γ}

/-- For a surjection from the free group on the chosen generators to `Γ`, the relations
in its kernel give a representation algebra for `Γ`. -/
def pointsEquivOfSurjective (hp : Function.Surjective p) :
    (RepresentationAlgebra R A (p.ker : Set (FreeGroup ι)) →ₐ[R] B) ≃
      (Γ →* WithConv (A →ₐ[R] B)) :=
  pointsEquiv.trans <| (QuotientGroup.liftEquiv (Subgroup.normalClosure (p.ker : Set (FreeGroup ι)))
    hp (Subgroup.normalClosure_eq_self _)).monoidHomCongrLeftEquiv

/-- Under the presentation by a kernel, evaluating at the image of a word is the same as
evaluating the corresponding presented word. -/
@[simp]
theorem pointsEquivOfSurjective_apply (hp : Function.Surjective p)
    (f : RepresentationAlgebra R A (p.ker : Set (FreeGroup ι)) →ₐ[R] B) (w : FreeGroup ι) :
    pointsEquivOfSurjective hp f (p w) = specialize f (PresentedGroup.mk _ w) := by
  let e : PresentedGroup (p.ker : Set (FreeGroup ι)) ≃* Γ :=
    QuotientGroup.liftEquiv _ hp (Subgroup.normalClosure_eq_self _)
  have he : e (PresentedGroup.mk _ w) = p w := QuotientGroup.liftEquiv_mk _ _ _ _
  calc
    pointsEquivOfSurjective hp f (p w) = specialize f (e.symm (p w)) := (rfl)
    _ = specialize f (PresentedGroup.mk _ w) :=
      congrArg (specialize f) ((congrArg e.symm he).symm.trans (e.symm_apply_apply _))

end Generators

omit [Finite ι] in
/-- The universal point is the specialization of the identity algebra map. -/
@[simp]
theorem specialize_id :
    specialize (AlgHom.id R (RepresentationAlgebra R A rels)) = universal := by
  simp [specialize]

/-- Equality of algebra maps can be checked on coordinate evaluations of the
universal representation. -/
@[ext]
theorem algHom_ext {f g : RepresentationAlgebra R A rels →ₐ[R] B}
    (h : ∀ (γ : PresentedGroup rels) (a : A),
      f ((universal (R := R) (A := A) γ).ofConv a) =
        g ((universal (R := R) (A := A) γ).ofConv a)) : f = g := by
  apply specialize_injective
  exact MonoidHom.ext fun γ ↦ WithConv.ofConv_injective <|
    AlgHom.ext fun a ↦ by simpa using h γ a

section Group

variable {κ ν : Type*}
variable {rels' : Set (FreeGroup κ)} {rels'' : Set (FreeGroup ν)}

/-- The coordinate algebra map induced by precomposition of representations with
a homomorphism of the presented groups. -/
def mapGroup (φ : PresentedGroup rels →* PresentedGroup rels') :
    RepresentationAlgebra R A rels →ₐ[R] RepresentationAlgebra R A rels' :=
  lift (universal.comp φ)

/-- On points, the coordinate algebra map acts by precomposition on representations. -/
@[simp]
theorem specialize_mapGroup (φ : PresentedGroup rels →* PresentedGroup rels')
    (f : RepresentationAlgebra R A rels' →ₐ[R] B) :
    specialize (f.comp (mapGroup (R := R) (A := A) φ)) = (specialize f).comp φ := by
  rw [specialize_comp, mapGroup, specialize_lift, specialize, MonoidHom.comp_assoc]

/-- Pullback of the universal representation along a group homomorphism acts on every
coordinate by evaluation at the image group element. -/
@[simp]
theorem mapGroup_universal (φ : PresentedGroup rels →* PresentedGroup rels')
    (γ : PresentedGroup rels) (a : A) :
    mapGroup (R := R) (A := A) φ ((universal (R := R) (A := A) γ).ofConv a) =
      (universal (R := R) (A := A) (φ γ)).ofConv a := by
  rw [← specialize_apply, mapGroup, specialize_lift, MonoidHom.comp_apply]

/-- The coordinate map for the identity group homomorphism is the identity. -/
@[simp]
theorem mapGroup_id :
    mapGroup (R := R) (A := A) (MonoidHom.id (PresentedGroup rels)) =
      AlgHom.id R (RepresentationAlgebra R A rels) := by
  apply specialize_injective
  simpa only [AlgHom.id_comp, specialize_id, MonoidHom.comp_id] using
    specialize_mapGroup (MonoidHom.id (PresentedGroup rels))
      (AlgHom.id R (RepresentationAlgebra R A rels))

variable [Finite κ]

/-- Coordinate maps compose in the same order as the group homomorphisms. -/
@[simp]
theorem mapGroup_comp (ψ : PresentedGroup rels' →* PresentedGroup rels'')
    (φ : PresentedGroup rels →* PresentedGroup rels') :
    mapGroup (R := R) (A := A) (ψ.comp φ) =
      (mapGroup (R := R) (A := A) ψ).comp (mapGroup (R := R) (A := A) φ) := by
  apply specialize_injective
  rw [specialize_mapGroup]
  simp only [mapGroup, specialize_lift, MonoidHom.comp_assoc]

/-- A group surjection induces a surjection of coordinate algebras. -/
theorem mapGroup_surjective (φ : PresentedGroup rels →* PresentedGroup rels')
    (hφ : Function.Surjective φ) :
    Function.Surjective (mapGroup (R := R) (A := A) φ) := by
  classical
  let f := mapGroup (R := R) (A := A) φ
  let q := quotient (R := R) (A := A) (rels := rels')
  have htop : f.range.comap q = ⊤ := by
    apply PiTensorProduct.eq_top_of_singleAlgHom_range_le
    intro i
    rintro _ ⟨a, rfl⟩
    rw [Subalgebra.mem_comap]
    obtain ⟨γ, hγ⟩ := hφ (PresentedGroup.of i)
    refine ⟨(universal (R := R) (A := A) γ).ofConv a, ?_⟩
    simp [f, q, hγ]
  intro y
  obtain ⟨x, rfl⟩ := quotient_surjective (R := R) (A := A) (rels := rels') y
  have hx : x ∈ f.range.comap q := by simp [htop]
  exact (Subalgebra.mem_comap _ _ _).mp hx

/-- An isomorphism of the presented groups induces a coordinate algebra isomorphism.
This compares presentations with different generators or relators. -/
def congrGroup (e : PresentedGroup rels ≃* PresentedGroup rels') :
    RepresentationAlgebra R A rels ≃ₐ[R] RepresentationAlgebra R A rels' :=
  AlgEquiv.ofAlgHom (mapGroup e.toMonoidHom) (mapGroup e.symm.toMonoidHom)
    (by rw [← mapGroup_comp]; simp) (by rw [← mapGroup_comp]; simp)

/-- An isomorphism of the presented groups identifies points by precomposition. -/
@[simp]
theorem specialize_congrGroup (e : PresentedGroup rels ≃* PresentedGroup rels')
    (f : RepresentationAlgebra R A rels' →ₐ[R] B) :
    specialize (f.comp (congrGroup (R := R) (A := A) e).toAlgHom) =
      (specialize f).comp e.toMonoidHom :=
  specialize_mapGroup e.toMonoidHom f

end Group

section Target

variable {A' A'' : Type*} [CommRing A'] [HopfAlgebra R A'] [CommRing A''] [HopfAlgebra R A'']

/-- A map of coordinate Hopf algebras induces an algebra map on representation coordinates,
corresponding to postcomposition by the associated map of affine groups. -/
def mapTarget (u : A →ₐc[R] A') :
    RepresentationAlgebra R A rels →ₐ[R] RepresentationAlgebra R A' rels :=
  lift (u.mapDomain.comp universal)

/-- On points, the coordinate map acts by postcomposition on representations. -/
@[simp]
theorem specialize_mapTarget (u : A →ₐc[R] A')
    (f : RepresentationAlgebra R A' rels →ₐ[R] B) :
    specialize (f.comp (mapTarget u)) = u.mapDomain.comp (specialize f) := by
  rw [specialize_comp, mapTarget, specialize_lift, specialize, ← MonoidHom.comp_assoc,
    ← BialgHom.mapValue_mapDomain, MonoidHom.comp_assoc]

/-- The coordinate map of the identity map of Hopf algebras is the identity. -/
@[simp]
theorem mapTarget_id :
    mapTarget (rels := rels) (BialgHom.id R A) =
      AlgHom.id R (RepresentationAlgebra R A rels) := by
  apply specialize_injective
  simpa only [AlgHom.id_comp, specialize_id, BialgHom.mapDomain_id, MonoidHom.id_comp] using
    specialize_mapTarget (BialgHom.id R A) (AlgHom.id R (RepresentationAlgebra R A rels))

/-- Coordinate maps respect composition of Hopf algebra maps. -/
@[simp]
theorem mapTarget_comp (v : A' →ₐc[R] A'') (u : A →ₐc[R] A') :
    mapTarget (rels := rels) (v.comp u) =
      (mapTarget (rels := rels) v).comp (mapTarget (rels := rels) u) := by
  apply specialize_injective
  rw [specialize_mapTarget]
  simp only [mapTarget, specialize_lift, BialgHom.mapDomain_comp, MonoidHom.comp_assoc]

/-- Precomposition in the group and postcomposition in the affine target commute. -/
theorem mapTarget_comp_mapGroup {κ : Type*} [Finite κ] {rels' : Set (FreeGroup κ)}
    (u : A →ₐc[R] A') (φ : PresentedGroup rels →* PresentedGroup rels') :
    (mapTarget u).comp (mapGroup (R := R) (A := A) φ) =
      (mapGroup (R := R) (A := A') φ).comp (mapTarget u) := by
  apply specialize_injective
  rw [specialize_mapGroup, specialize_mapTarget]
  simp only [mapGroup, mapTarget, specialize_lift, MonoidHom.comp_assoc]

end Target

end RepresentationAlgebra
end TauCeti
