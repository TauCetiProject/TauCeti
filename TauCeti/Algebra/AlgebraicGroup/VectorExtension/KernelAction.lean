/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Action
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.VectorExtension
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Linearity
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Section
import TauCeti.Algebra.Coalgebra.Comodule.Yoneda

/-!
# The action of the quotient on the kernel of a vector extension

Let `1 → N → E → D → 1` be a short exact sequence of affine groups in which `N = Spec (Sym P)` is
the vector group of a finite projective module `P`. As `N` is commutative, conjugation in `E`
defines an action of `D` on `N`. Over a commutative `ℚ`-algebra every homomorphism of vector groups
is linear, so this action is a representation of `D` on the dual module of `P`, whose scalar
extensions are the points of `N`.

The action is constructed on points, naturally in the value algebra: conjugation descends from the
points of `E` to those of `D` (`TauCeti.GroupExtension.conjActOfSection`), and is linear
(`TauCeti.AdditiveGroup.linearAutOfNaturality`). It is turned into a comodule structure by the
Yoneda lemma (`TauCeti.Comodule.dualOfNaturality`).

## Main declarations

In the `TauCeti.CommHopfAlgCat.IsShortExact` namespace:

* `kernelComodule`: the representation of `D` on the dual module of `P`, for an extension of `D` by
  the vector group of `P`.
* `conjAct_eq_endOfPoint_kernelComodule`: the points of `E` act on those of `N` through it.
* `conj_eq_endOfPoint_kernelComodule`: the same, as conjugation in the points of `E`, in the form
  taken by the splitting theorems for vector extensions.
* `exists_groupLike_conj_eq`: over every commutative ring, a reduced group acts on the kernel `𝔾ₐ`
  of an extension through a character.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 15.31.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

variable {R : Type u} [CommRing R] {D E : _root_.CommHopfAlgCat.{u} R}
  {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R P)}
  (h : IsShortExact p i) (s : E →ₐ[R] D)
  (hs : s.comp p.hom.toAlgHom = AlgHom.id R D)

/-- The conjugation action on the kernel is natural in the value algebra. -/
private theorem rTensor_conjAct {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (e : WithConv (E →ₐ[R] A))
    (x : A ⊗[R] Module.Dual R P) :
    LinearMap.rTensor (Module.Dual R P) φ.hom.toLinearMap
        ((h.vectorPointsExtension s hs A).conjAct e (.ofAdd x)).toAdd =
      ((h.vectorPointsExtension s hs B).conjAct (AlgHom.mapValue φ.hom e)
        (.ofAdd (LinearMap.rTensor (Module.Dual R P) φ.hom.toLinearMap x))).toAdd := by
  apply Multiplicative.ofAdd.injective
  apply (h.vectorPointsExtension s hs B).inl_injective
  rw [← mapValue_vectorPointsExtension_inl, ofAdd_toAdd, ofAdd_toAdd,
    GroupExtension.inl_conjAct_comm, GroupExtension.inl_conjAct_comm, map_mul, map_mul, map_inv,
    mapValue_vectorPointsExtension_inl]

/-- Conjugation by the points of the extension, on the points of the vector group. -/
private noncomputable def pointsAct (A : Type u) [CommRing A] [Algebra R A] :
    WithConv (E →ₐ[R] A) →* MulAut (WithConv (SymmetricAlgebra R P →ₐ[R] A)) :=
  (MulAut.congr (AdditiveGroup.tensorPointsMulEquiv P A)).toMonoidHom.comp
    (h.vectorPointsExtension s hs (CommAlgCat.of R A)).conjAct

private theorem pointsAct_apply (A : Type u) [CommRing A] [Algebra R A] (e : WithConv (E →ₐ[R] A))
    (x : A ⊗[R] Module.Dual R P) :
    h.pointsAct s hs A e (AdditiveGroup.tensorPointsMulEquiv P A (.ofAdd x)) =
      AdditiveGroup.tensorPointsMulEquiv P A
        ((h.vectorPointsExtension s hs (CommAlgCat.of R A)).conjAct e (.ofAdd x)) := by
  simp [pointsAct]

private theorem mapValue_pointsAct (A B : Type u) [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (e : WithConv (E →ₐ[R] A))
    (n : WithConv (SymmetricAlgebra R P →ₐ[R] A)) :
    AlgHom.mapValue φ (h.pointsAct s hs A e n) =
      h.pointsAct s hs B (AlgHom.mapValue φ e) (AlgHom.mapValue φ n) := by
  obtain ⟨x, rfl⟩ := (AdditiveGroup.tensorPointsMulEquiv P A).surjective n
  induction x using Multiplicative.rec with | ofAdd x
  rw [pointsAct_apply, AdditiveGroup.mapValue_tensorPointsMulEquiv, pointsAct_apply,
    ← ofAdd_toAdd ((h.vectorPointsExtension s hs (CommAlgCat.of R A)).conjAct e (.ofAdd x)),
    AdditiveGroup.mapValue_tensorPointsMulEquiv]
  exact congrArg (AdditiveGroup.tensorPointsMulEquiv P B)
    (congrArg Multiplicative.ofAdd (h.rTensor_conjAct s hs (CommAlgCat.ofHom φ) e x))

/-- The action of the points of the quotient on the points of the vector group: as the kernel is
commutative, conjugation descends to the quotient (`TauCeti.GroupExtension.conjActOfSection`). -/
private noncomputable def quotientPointsAct (A : Type u) [CommRing A] [Algebra R A] :
    WithConv (D →ₐ[R] A) →* MulAut (WithConv (SymmetricAlgebra R P →ₐ[R] A)) :=
  (MulAut.congr (AdditiveGroup.tensorPointsMulEquiv P A)).toMonoidHom.comp
    (GroupExtension.conjActOfSection (h.vectorPointsSection s hs (CommAlgCat.of R A)))

private theorem quotientPointsAct_mapDomain (A : Type u) [CommRing A] [Algebra R A]
    (e : WithConv (E →ₐ[R] A)) :
    h.quotientPointsAct s hs A (BialgHom.mapDomain p.hom e) = h.pointsAct s hs A e := by
  rw [quotientPointsAct, pointsAct, MonoidHom.comp_apply, MonoidHom.comp_apply,
    GroupExtension.conjActOfSection_apply, GroupExtension.conjAct_eq_of_rightHom_eq (e' := e)
      (by rw [GroupExtension.Section.rightHom_section, vectorPointsExtension_rightHom])]

private theorem mapValue_quotientPointsAct (A B : Type u) [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (d : WithConv (D →ₐ[R] A))
    (n : WithConv (SymmetricAlgebra R P →ₐ[R] A)) :
    AlgHom.mapValue φ (h.quotientPointsAct s hs A d n) =
      h.quotientPointsAct s hs B (AlgHom.mapValue φ d) (AlgHom.mapValue φ n) := by
  rw [← h.mapDomain_vectorPointsSection s hs (CommAlgCat.of R A) d,
    ← BialgHom.mapDomain_mapValue_apply, quotientPointsAct_mapDomain, quotientPointsAct_mapDomain,
    mapValue_pointsAct]

section Linear

variable [Algebra ℚ R]

/-- The linear action of the quotient on the linear maps `P →ₗ[R] A` of the points of the kernel,
induced by conjugation (`TauCeti.AdditiveGroup.linearAutOfNaturality`). -/
private noncomputable def quotientAct (A : Type u) [CommRing A] [Algebra R A] :
    WithConv (D →ₐ[R] A) →* Module.End A (P →ₗ[R] A) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (AdditiveGroup.linearAutOfNaturality (h.quotientPointsAct s hs)
      (h.mapValue_quotientPointsAct s hs) A)

private theorem quotientAct_mapValue (A B : Type u) [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (d : WithConv (D →ₐ[R] A)) (f : P →ₗ[R] A) :
    φ.toLinearMap ∘ₗ h.quotientAct s hs A d f =
      h.quotientAct s hs B (AlgHom.mapValue φ d) (φ.toLinearMap ∘ₗ f) :=
  AdditiveGroup.linearAutOfNaturality_mapValue _ (h.mapValue_quotientPointsAct s hs) A B φ d f

private theorem quotientAct_mapDomain_baseChangeLinearMapEquiv (A : Type u) [CommRing A]
    [Algebra R A] (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P) :
    h.quotientAct s hs A (BialgHom.mapDomain p.hom e) (Module.Dual.baseChangeLinearMapEquiv x) =
      Module.Dual.baseChangeLinearMapEquiv
        ((h.vectorPointsExtension s hs (CommAlgCat.of R A)).conjAct e (.ofAdd x)).toAdd := by
  rw [← AdditiveGroup.toLinearMap_tensorPointsMulEquiv_comp_ι,
    ← AdditiveGroup.toLinearMap_tensorPointsMulEquiv_comp_ι, ofAdd_toAdd, ← pointsAct_apply,
    ← quotientPointsAct_mapDomain]
  exact AdditiveGroup.linearAutOfNaturality_apply _ (h.mapValue_quotientPointsAct s hs) A _ _

/-- **The representation on the kernel of a vector extension.** Over a commutative `ℚ`-algebra,
let `1 → N → E → D → 1` be an extension of an affine group `D` by the vector group
`N = Spec (Sym P)` of a finite projective module `P`. The points of `N` are the scalar extensions
of the dual module of `P`. As `N` is commutative, conjugation in `E` defines an action of `D` on
`N`; it is linear, so it is a comodule structure over the coordinate algebra of `D` on the dual
module of `P`. The points of `E` act by conjugation through it
(`conjAct_eq_endOfPoint_kernelComodule`). -/
@[instance_reducible]
noncomputable def kernelComodule : Comodule R D (Module.Dual R P) :=
  Comodule.dualOfNaturality
    (h.quotientAct_mapValue h.regularVectorSection h.regularVectorSection_comp)

/-- Conjugation by a point `e` of an extension by a vector group is the action of the image of `e`
in the quotient, through the representation `kernelComodule` on the kernel. The conjugation action
does not depend on the section `s`, which only enters the bundled extension of point groups. -/
theorem conjAct_eq_endOfPoint_kernelComodule (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A))
    (x : A ⊗[R] Module.Dual R P) :
    letI := h.kernelComodule
    (h.vectorPointsExtension s hs A).conjAct e (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (Comodule.endOfPoint (Module.Dual R P)
        ((h.vectorPointsExtension s hs A).rightHom e).ofConv x) := by
  let s₀ := h.regularVectorSection
  have hs₀ := h.regularVectorSection_comp
  have hconj : (h.vectorPointsExtension s hs A).conjAct e (.ofAdd x) =
      (h.vectorPointsExtension s₀ hs₀ A).conjAct e (.ofAdd x) := by
    apply (h.vectorPointsExtension s hs A).inl_injective
    rw [GroupExtension.inl_conjAct_comm]
    simp only [vectorPointsExtension_inl]
    rw [← h.vectorPointsExtension_inl s₀ hs₀, ← h.vectorPointsExtension_inl s₀ hs₀,
      GroupExtension.inl_conjAct_comm]
  apply Multiplicative.toAdd.injective
  apply (Module.Dual.baseChangeLinearMapEquiv).injective
  rw [hconj, ← quotientAct_mapDomain_baseChangeLinearMapEquiv, toAdd_ofAdd,
    vectorPointsExtension_rightHom]
  exact (Comodule.baseChangeLinearMapEquiv_endOfPoint_dualOfNaturality
    (h.quotientAct_mapValue s₀ hs₀) A _ x).symm

/-- Conjugation by a point `e` of an extension by a vector group acts on the points of the kernel
through the representation `kernelComodule`, as the image of `e` in the quotient. This is the
linear-action hypothesis of the splitting and conjugacy theorems for vector extensions, such as
`TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_of_linearlyReductive`. -/
theorem conj_eq_endOfPoint_kernelComodule (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A))
    (x : A ⊗[R] Module.Dual R P) :
    letI := h.kernelComodule
    e * BialgHom.mapDomain i.hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)) * e⁻¹ =
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P) (BialgHom.mapDomain p.hom e).ofConv x))) := by
  have hpoint := congrArg
    (h.vectorPointsExtension h.regularVectorSection h.regularVectorSection_comp A).inl
    (h.conjAct_eq_endOfPoint_kernelComodule h.regularVectorSection
      h.regularVectorSection_comp A e x)
  rwa [GroupExtension.inl_conjAct_comm, vectorPointsExtension_inl, vectorPointsExtension_inl,
    vectorPointsExtension_rightHom] at hpoint

end Linear

section AdditiveGroup

variable {j : E ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R R)}

/-- **A reduced group acts on an additive kernel through a character.** Let `1 → 𝔾ₐ → E → D → 1`
be an extension of affine groups over a commutative ring with `D` reduced. Then there is a character
`χ` of `D` such that conjugation by a point `e` of `E` multiplies the parameter of a point of `𝔾ₐ`
by the value of `χ` at the image of `e` in `D`.

No hypothesis on the characteristic is needed. Over a commutative `ℚ`-algebra this is the action
`kernelComodule` of `D` on the kernel, for which `D` need not be reduced. -/
theorem exists_groupLike_conj_eq [IsReduced D] (h : IsShortExact p j) :
    ∃ χ : GroupLike R D, ∀ (A : Type u) [CommRing A] [Algebra R A] (e : WithConv (E →ₐ[R] A))
      (n : WithConv (SymmetricAlgebra R R →ₐ[R] A)),
      e * BialgHom.mapDomain j.hom n * e⁻¹ =
        BialgHom.mapDomain j.hom (AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd
          (e.ofConv (p.hom χ) * (AdditiveGroup.gaPointsMulEquiv n).toAdd))) := by
  let s := h.regularVectorSection
  have hs := h.regularVectorSection_comp
  -- The classification of actions on `𝔾ₐ` ranges over commutative semirings `A`. An algebra over
  -- a ring is itself a ring, with the given semiring structure.
  obtain ⟨χ, hχ, -⟩ := AdditiveGroup.existsUnique_groupLike_mulAut_act_eq_mul_of_naturality
    (fun A _ _ ↦ letI : CommRing A := (algebraMap R A).commSemiringToCommRing
      h.quotientPointsAct s hs A)
    (fun A B _ _ _ _ φ d n ↦ letI : CommRing A := (algebraMap R A).commSemiringToCommRing
      letI : CommRing B := (algebraMap R B).commSemiringToCommRing
      h.mapValue_quotientPointsAct s hs A B φ d n)
  refine ⟨χ, fun A rA _ e n ↦ ?_⟩
  have hn := hχ A (BialgHom.mapDomain p.hom e) n
  rw [BialgHom.mapDomain_apply_apply] at hn
  rw [← hn, MulEquiv.symm_apply_apply]
  -- The ring structure recovered from the semiring structure gives the same action, by naturality
  -- along the identity.
  have hid := @mapValue_quotientPointsAct R _ D E R _ _ _ _ p j h s hs A A
    (algebraMap R A).commSemiringToCommRing _ rA _ (AlgHom.id R A)
      (BialgHom.mapDomain p.hom e) n
  simp only [AlgHom.mapValue_id, MonoidHom.id_apply] at hid
  rw [hid, quotientPointsAct_mapDomain]
  obtain ⟨x, rfl⟩ := (AdditiveGroup.tensorPointsMulEquiv R A).surjective n
  induction x using Multiplicative.rec with | ofAdd x
  rw [pointsAct_apply, ← h.vectorPointsExtension_inl s hs (CommAlgCat.of R A),
    ← h.vectorPointsExtension_inl s hs (CommAlgCat.of R A), GroupExtension.inl_conjAct_comm]

end AdditiveGroup

end TauCeti.CommHopfAlgCat.IsShortExact
