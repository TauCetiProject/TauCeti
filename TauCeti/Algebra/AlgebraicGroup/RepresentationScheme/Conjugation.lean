/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The conjugation action on the representation scheme

Let `G` be an affine group scheme over `k` with coordinate Hopf algebra `A`, and let `Γ` be a group
with a finite generating family `s`. The group scheme `G` acts on the right on the representation
scheme `Hom(Γ, G)` by conjugation, `(ρ, g) ↦ g⁻¹ ρ g`. This file defines the action on points,
natural in the algebra of values, and takes from it the comodule algebra structure of the
representing algebra over `A`. The acted-on variable is the first tensor factor of the coaction, as
`TauCeti.ComoduleAlgebra` requires, and conjugating by the inverse point makes the coaction
coassociative.

## Main declarations

* `TauCeti.RepresentationScheme.conjugationAction`: the action on points.
* `TauCeti.RepresentationScheme.conjugationCoactAlgHom`: the coordinate map of the action.
* `TauCeti.RepresentationScheme.conjugationComoduleAlgebra`: the action as a comodule algebra.
* `TauCeti.RepresentationScheme.homEquiv_pointAct`: on points the action is `(ρ, g) ↦ g⁻¹ ρ g`.
* `TauCeti.RepresentationScheme.exists_pointAct_eq_iff_mem_orbit`: two points are in the same orbit
  exactly when their homomorphisms are conjugate.
* `TauCeti.RepresentationScheme.conjugationCoactAlgHom_universalHom`,
  `TauCeti.RepresentationScheme.conjugationCoactAlgHom_mk_singleAlgHom`: evaluation at an
  element of `Γ`, and on the generators, is equivariant.
* `TauCeti.RepresentationScheme.universalHom_mem_coinvariants`: a class function on `G`, evaluated
  at the image of an element of `Γ`, is an invariant function on the representation scheme.
-/

public section

open PiTensorProduct WithConv
open scoped TensorProduct

namespace TauCeti

namespace RepresentationScheme

universe u v w t

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [_root_.HopfAlgebra k A]
  {Γ : Type t} {S : Type w} [Group Γ] [Fintype S] [DecidableEq S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤) {R : Type*} [CommSemiring R] [Algebra k R]

/-- The right action `(ρ, g) ↦ g⁻¹ ρ g` of an affine group scheme on the points of the
representation scheme. -/
noncomputable def conjugationAction :
    ComoduleAlgebra.NaturalAction k A (RepresentationAlgebra k A s) where
  act p g := (homEquiv hs).symm ((MulAut.conj g⁻¹).toMonoidHom.comp (homEquiv hs p))
  act_one p := (homEquiv hs).symm_apply_eq.mpr <| MonoidHom.ext fun γ ↦ by simp
  act_mul p g h := congrArg (homEquiv hs).symm <| MonoidHom.ext fun γ ↦ by
    rw [Equiv.apply_symm_apply]
    simp [mul_assoc]
  comp_act φ p g := (homEquiv hs).injective <| MonoidHom.ext fun γ ↦ by
    rw [homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, homEquiv_comp]
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulAut.conj_apply, inv_inv]
    simp only [map_mul, map_inv]

/-- The conjugation action on points, through the homomorphisms attached to the points. For points
with values in an algebra in any universe, see `TauCeti.RepresentationScheme.homEquiv_pointAct`. -/
theorem homEquiv_conjugationAction_act {R : Type max u v w} [CommSemiring R] [Algebra k R]
    (f : RepresentationAlgebra k A s →ₐ[k] R) (g : WithConv (A →ₐ[k] R)) :
    homEquiv hs ((conjugationAction hs).act f g) =
      (MulAut.conj g⁻¹).toMonoidHom.comp (homEquiv hs f) :=
  (homEquiv hs).apply_symm_apply _

variable (k A) in
/-- The coordinate map of the right action `(ρ, g) ↦ g⁻¹ ρ g` of an affine group scheme on the
representation scheme. -/
noncomputable def conjugationCoactAlgHom :
    RepresentationAlgebra k A s →ₐ[k] RepresentationAlgebra k A s ⊗[k] A :=
  (conjugationAction hs).coactAlgHom

/-- The coaction of the conjugation action on points is `conjugationCoactAlgHom`. -/
@[simp]
theorem coactAlgHom_conjugationAction :
    (conjugationAction hs).coactAlgHom = conjugationCoactAlgHom k A hs := (rfl)

/-- The coaction carries the universal homomorphism to its conjugate by the universal point. -/
theorem mapValue_conjugationCoactAlgHom_universalHom (γ : Γ) :
    AlgHom.mapValue (conjugationCoactAlgHom k A hs) (universalHom k A hs γ) =
      (toConv (Algebra.TensorProduct.includeRight :
          A →ₐ[k] RepresentationAlgebra k A s ⊗[k] A))⁻¹ *
        AlgHom.mapValue Algebra.TensorProduct.includeLeft (universalHom k A hs γ) *
        toConv Algebra.TensorProduct.includeRight := by
  rw [← MonoidHom.comp_apply, ← homEquiv_apply, conjugationCoactAlgHom,
    ComoduleAlgebra.NaturalAction.coactAlgHom_def, homEquiv_conjugationAction_act, homEquiv_apply]
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulAut.conj_apply, inv_inv]

/-- For each `γ` the evaluation `ρ ↦ ρ γ` from the representation scheme to `G` is equivariant for
the conjugation actions. -/
@[simp↓]
theorem conjugationCoactAlgHom_universalHom (γ : Γ) (a : A) :
    conjugationCoactAlgHom k A hs ((universalHom k A hs γ).ofConv a) =
      Algebra.TensorProduct.map (universalHom k A hs γ).ofConv (AlgHom.id k A)
        (HopfAlgebra.conjugationCoactAlgHom k A a) := by
  have h : AlgHom.mapValue (conjugationCoactAlgHom k A hs) (universalHom k A hs γ) =
      AlgHom.mapValue (Algebra.TensorProduct.map (universalHom k A hs γ).ofConv (AlgHom.id k A))
        (toConv (HopfAlgebra.conjugationCoactAlgHom k A)) := by
    rw [mapValue_conjugationCoactAlgHom_universalHom, HopfAlgebra.toConv_conjugationCoactAlgHom,
      map_mul, map_mul, map_inv]
    simp only [AlgHom.mapValue_apply, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] using
    AlgHom.congr_fun (congrArg WithConv.ofConv h) a

/-- Evaluation on the generators is equivariant for conjugation: the coaction on the coordinates of
the `i`-th generator is the conjugation coaction of `G` on itself. It is a pre-simp lemma since
`PiTensorProduct.singleAlgHom_apply` would otherwise expand the factor inclusion first. -/
@[simp↓]
theorem conjugationCoactAlgHom_mk_singleAlgHom (i : S) (a : A) :
    conjugationCoactAlgHom k A hs
        (mk k A s (singleAlgHom (R := k) (A := fun _ : S ↦ A) i a)) =
      Algebra.TensorProduct.map ((mk k A s).comp (singleAlgHom (A := fun _ : S ↦ A) i))
        (AlgHom.id k A) (HopfAlgebra.conjugationCoactAlgHom k A a) := by
  have h : (universalHom k A hs (s i)).ofConv =
      (mk k A s).comp (singleAlgHom (A := fun _ : S ↦ A) i) :=
    AlgHom.ext fun b ↦ universalHom_apply_generator hs i b
  rw [← universalHom_apply_generator hs, conjugationCoactAlgHom_universalHom, h]

/-- An algebra homomorphism on `Hom(Γ, G) × G`, after the coaction, sends the universal homomorphism
to the conjugate of its first component by its second component. -/
theorem mapValue_comp_conjugationCoactAlgHom_universalHom
    (f : RepresentationAlgebra k A s ⊗[k] A →ₐ[k] R) (γ : Γ) :
    AlgHom.mapValue (f.comp (conjugationCoactAlgHom k A hs)) (universalHom k A hs γ) =
      (toConv (f.comp Algebra.TensorProduct.includeRight))⁻¹ *
        AlgHom.mapValue (f.comp Algebra.TensorProduct.includeLeft) (universalHom k A hs γ) *
        toConv (f.comp Algebra.TensorProduct.includeRight) := by
  rw [AlgHom.mapValue_comp, MonoidHom.comp_apply, mapValue_conjugationCoactAlgHom_universalHom,
    map_mul, map_mul, map_inv, AlgHom.mapValue_comp, MonoidHom.comp_apply]
  simp only [AlgHom.mapValue_apply]

/-- **The conjugation action of an affine group scheme on the representation scheme**, as a
comodule algebra structure on the representing algebra. Its coaction is
`TauCeti.RepresentationScheme.conjugationCoactAlgHom`. It is not an instance, since it depends on
the proof that `s` generates `Γ`. -/
@[implicit_reducible]
noncomputable def conjugationComoduleAlgebra :
    ComoduleAlgebra k A (RepresentationAlgebra k A s) :=
  (conjugationAction hs).toComoduleAlgebra

/-- The coaction of the conjugation comodule algebra is `conjugationCoactAlgHom`. It is not a simp
lemma, since `TauCeti.ComoduleAlgebra.NaturalAction.coactAlgHom_toComoduleAlgebra` and
`coactAlgHom_conjugationAction` already prove it by `simp`. -/
theorem conjugationComoduleAlgebra_coactAlgHom :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    ComoduleAlgebra.coactAlgHom k A (RepresentationAlgebra k A s) =
      conjugationCoactAlgHom k A hs :=
  ((conjugationAction hs).coactAlgHom_toComoduleAlgebra).trans (coactAlgHom_conjugationAction hs)

/-- **The conjugation action on points** sends a homomorphism `ρ : Γ →* G(R)` and `g : G(R)` to
`g⁻¹ ρ g`. The points may take values in any commutative algebra, in any universe. -/
theorem homEquiv_pointAct (f : RepresentationAlgebra k A s →ₐ[k] R) (g : WithConv (A →ₐ[k] R)) :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    homEquiv hs (f.pointAct g) = (MulAut.conj g⁻¹).toMonoidHom.comp (homEquiv hs f) := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  refine MonoidHom.ext fun γ ↦ ?_
  rw [AlgHom.pointAct_def, conjugationComoduleAlgebra_coactAlgHom, homEquiv_apply,
    MonoidHom.comp_apply, mapValue_comp_conjugationCoactAlgHom_universalHom,
    Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeRight',
    toConv_ofConv]
  simp [homEquiv_apply]

/-- **Orbits on points.** A point `q` with values in `R` is a translate of a point `p` exactly when
the homomorphism `Γ →* G(R)` of `q` lies in the orbit of that of `p` under conjugation by `G(R)`. -/
theorem exists_pointAct_eq_iff_mem_orbit {p q : RepresentationAlgebra k A s →ₐ[k] R} :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    (∃ g : WithConv (A →ₐ[k] R), p.pointAct g = q) ↔
      homEquiv hs q ∈ MulAction.orbit (ConjAct (WithConv (A →ₐ[k] R))) (homEquiv hs p) := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  have h (g : WithConv (A →ₐ[k] R)) :
      p.pointAct g = q ↔ ConjAct.toConjAct g⁻¹ • homEquiv hs p = homEquiv hs q := by
    rw [← (homEquiv hs).injective.eq_iff, homEquiv_pointAct, MonoidHom.conjAct_smul_def,
      ConjAct.ofConjAct_toConjAct]
  rw [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨ConjAct.toConjAct g⁻¹, (h g).mp hg⟩,
    fun ⟨c, hc⟩ ↦ ⟨(ConjAct.ofConjAct c)⁻¹, (h _).mpr ?_⟩⟩
  rwa [inv_inv, ConjAct.toConjAct_ofConjAct]

/-- Functoriality in the group and affine group scheme intertwines the right conjugation
actions on points. -/
theorem pointAct_comp_map {A' : Type*} [CommRing A'] [_root_.HopfAlgebra k A']
    {Γ' S' : Type*} [Group Γ'] [Fintype S'] [DecidableEq S'] {s' : S' → Γ'}
    (hs' : Subgroup.closure (Set.range s') = ⊤) (α : Γ' →* Γ) (φ : A' →ₐc[k] A)
    (p : RepresentationAlgebra k A s →ₐ[k] R) (g : WithConv (A →ₐ[k] R)) :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    letI := conjugationComoduleAlgebra (k := k) (A := A') hs'
    (p.comp (map hs s' α φ)).pointAct (BialgHom.mapDomain φ g) =
      (p.pointAct g).comp (map hs s' α φ) := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  let := conjugationComoduleAlgebra (k := k) (A := A') hs'
  apply (homEquiv hs').injective
  rw [homEquiv_pointAct, homEquiv_comp_map, homEquiv_comp_map, homEquiv_pointAct]
  ext γ a
  simp [map_mul, map_inv]

/-- **Class functions give invariant functions on the representation scheme.** If `a` is a
conjugation-invariant function on `G`, then `ρ ↦ a (ρ γ)` is invariant under conjugation for every
`γ : Γ`. -/
theorem universalHom_mem_coinvariants (γ : Γ) {a : A}
    (ha : a ∈ HopfAlgebra.conjugationInvariants k A) :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    (universalHom k A hs γ).ofConv a ∈
      ComoduleAlgebra.coinvariants k A (RepresentationAlgebra k A s) := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  rw [ComoduleAlgebra.mem_coinvariants, ← ComoduleAlgebra.coactAlgHom_apply,
    conjugationComoduleAlgebra_coactAlgHom, conjugationCoactAlgHom_universalHom,
    HopfAlgebra.mem_conjugationInvariants.mp ha, Algebra.TensorProduct.map_tmul, map_one]

end RepresentationScheme

end TauCeti
