/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.VectorExtension
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Linearity
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Section
import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Averaging
import TauCeti.Algebra.Coalgebra.Comodule.Yoneda

/-!
# Splitting extensions of linearly reductive groups by vector groups

Let `1 → N → E → D → 1` be a short exact sequence of affine groups in which `N = Spec (Sym P)` is
the vector group of a finite-dimensional space `P`. This file proves that over a field of
characteristic zero it splits if `D` is linearly reductive: there is a homomorphism of affine groups
`D → E` that is a section of `E → D`.

The argument is the one for abstract groups. As `N` is commutative, conjugation in `E` defines an
action of `D` on `N`. In characteristic zero every homomorphism of vector groups is linear, so this
action is a representation of `D` on the space `P*` of points of `N`. A regular section of the map
of schemes `E → D` exists (`TauCeti.CommHopfAlgCat.IsShortExact.regularVectorSection`), and its
factor set is a 2-cocycle of `D` with values in `P*`. Averaging over the linearly reductive group
`D` writes this cocycle as a coboundary, and correcting the section by it gives a homomorphism.

The action is constructed on points, naturally in the value algebra, and turned into a comodule
structure by the Yoneda lemma (`TauCeti.Comodule.dualOfNaturality`). This part works over every
commutative `ℚ`-algebra, for a finite projective module `P`.

## Main declarations

In the `TauCeti.CommHopfAlgCat.IsShortExact` namespace:

* `kernelComodule`: the representation of `D` on the dual module of `P`, for an extension of `D` by
  the vector group of `P`.
* `conjAct_eq_endOfPoint_kernelComodule`: the points of `E` act on those of `N` through it.
* `exists_comp_eq_id_of_linearlyReductive`: an extension of a linearly reductive group by a vector
  group splits in characteristic zero.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 15.31 and Theorem 16.26.
* G. Hochschild, *Cohomology of algebraic linear groups*, Illinois J. Math. 5 (1961), 492–519.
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

/-- The kernel is commutative, so it acts trivially on itself by conjugation, and the conjugation
action factors through the quotient. -/
private theorem conjAct_eq_of_mapDomain_eq (A : CommAlgCat.{u} R) {e e' : WithConv (E →ₐ[R] A)}
    (he : BialgHom.mapDomain p.hom e = BialgHom.mapDomain p.hom e') :
    (h.vectorPointsExtension s hs A).conjAct e = (h.vectorPointsExtension s hs A).conjAct e' := by
  obtain ⟨n, hn⟩ : e * e'⁻¹ ∈ (h.vectorPointsExtension s hs A).inl.range := by
    rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      vectorPointsExtension_rightHom, map_mul, map_inv, he, mul_inv_cancel]
  have h1 : (h.vectorPointsExtension s hs A).conjAct
      ((h.vectorPointsExtension s hs A).inl n) = 1 := by
    ext m : 1
    apply (h.vectorPointsExtension s hs A).inl_injective
    rw [GroupExtension.inl_conjAct_comm, ← map_inv, ← map_mul, ← map_mul, mul_comm n,
      mul_inv_cancel_right, MulAut.one_apply]
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← hn, h1]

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

private theorem mapDomain_vectorPointsSection (A : Type u) [CommRing A] [Algebra R A]
    (d : WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain p.hom (h.vectorPointsSection s hs (CommAlgCat.of R A) d) = d := by
  rw [← h.vectorPointsExtension_rightHom s hs (CommAlgCat.of R A)]
  exact (h.vectorPointsSection s hs (CommAlgCat.of R A)).rightHom_section d

section Linear

variable [Algebra ℚ R]

/-- The `A`-linear automorphism of the linear maps `P →ₗ[R] A` induced by conjugation by a point
of the extension. -/
private noncomputable def linearAct (A : Type u) [CommRing A] [Algebra R A] :
    WithConv (E →ₐ[R] A) →* Module.End A (P →ₗ[R] A) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (AdditiveGroup.linearAutOfNaturality (h.pointsAct s hs) (h.mapValue_pointsAct s hs) A)

private theorem linearAct_mapValue (A B : Type u) [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (e : WithConv (E →ₐ[R] A)) (f : P →ₗ[R] A) :
    φ.toLinearMap ∘ₗ h.linearAct s hs A e f =
      h.linearAct s hs B (AlgHom.mapValue φ e) (φ.toLinearMap ∘ₗ f) :=
  AdditiveGroup.linearAutOfNaturality_mapValue _ (h.mapValue_pointsAct s hs) A B φ e f

private theorem linearAct_baseChangeLinearMapEquiv (A : Type u) [CommRing A] [Algebra R A]
    (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P) :
    h.linearAct s hs A e (Module.Dual.baseChangeLinearMapEquiv x) =
      Module.Dual.baseChangeLinearMapEquiv
        ((h.vectorPointsExtension s hs (CommAlgCat.of R A)).conjAct e (.ofAdd x)).toAdd := by
  rw [← AdditiveGroup.toLinearMap_tensorPointsMulEquiv_comp_ι,
    ← AdditiveGroup.toLinearMap_tensorPointsMulEquiv_comp_ι, ofAdd_toAdd, ← pointsAct_apply]
  exact AdditiveGroup.linearAutOfNaturality_apply _ (h.mapValue_pointsAct s hs) A e _

private theorem linearAct_eq_of_mapDomain_eq (A : Type u) [CommRing A] [Algebra R A]
    {e e' : WithConv (E →ₐ[R] A)}
    (he : BialgHom.mapDomain p.hom e = BialgHom.mapDomain p.hom e') :
    h.linearAct s hs A e = h.linearAct s hs A e' := by
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨x, rfl⟩ := Module.Dual.baseChangeLinearMapEquiv.surjective f
  rw [linearAct_baseChangeLinearMapEquiv, linearAct_baseChangeLinearMapEquiv,
    h.conjAct_eq_of_mapDomain_eq s hs (CommAlgCat.of R A) he]

/-- The linear action of the quotient on the linear maps `P →ₗ[R] A` of the points of the kernel:
a point acts by conjugation by its image under the section. -/
private noncomputable def quotientAct (A : Type u) [CommRing A] [Algebra R A] :
    WithConv (D →ₐ[R] A) →* Module.End A (P →ₗ[R] A) where
  toFun d := h.linearAct s hs A (h.vectorPointsSection s hs (CommAlgCat.of R A) d)
  map_one' := by
    rw [← map_one (h.linearAct s hs A)]
    exact h.linearAct_eq_of_mapDomain_eq s hs A
      ((h.mapDomain_vectorPointsSection s hs A 1).trans (map_one _).symm)
  map_mul' d d' := by
    rw [← map_mul (h.linearAct s hs A)]
    refine h.linearAct_eq_of_mapDomain_eq s hs A ?_
    rw [map_mul (BialgHom.mapDomain p.hom), mapDomain_vectorPointsSection,
      mapDomain_vectorPointsSection, mapDomain_vectorPointsSection]

private theorem quotientAct_mapDomain (A : Type u) [CommRing A] [Algebra R A]
    (e : WithConv (E →ₐ[R] A)) :
    h.quotientAct s hs A (BialgHom.mapDomain p.hom e) = h.linearAct s hs A e :=
  h.linearAct_eq_of_mapDomain_eq s hs A (h.mapDomain_vectorPointsSection s hs A _)

private theorem quotientAct_mapValue (A B : Type u) [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (d : WithConv (D →ₐ[R] A)) (f : P →ₗ[R] A) :
    φ.toLinearMap ∘ₗ h.quotientAct s hs A d f =
      h.quotientAct s hs B (AlgHom.mapValue φ d) (φ.toLinearMap ∘ₗ f) := by
  obtain ⟨e, rfl⟩ : ∃ e, BialgHom.mapDomain p.hom e = d :=
    ⟨_, h.mapDomain_vectorPointsSection s hs A d⟩
  rw [← BialgHom.mapDomain_mapValue_apply, quotientAct_mapDomain, quotientAct_mapDomain,
    linearAct_mapValue]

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
  rw [hconj, ← linearAct_baseChangeLinearMapEquiv, toAdd_ofAdd, vectorPointsExtension_rightHom]
  exact (DFunLike.congr_fun (h.quotientAct_mapDomain s₀ hs₀ A e) _).symm.trans
    (Comodule.baseChangeLinearMapEquiv_endOfPoint_dualOfNaturality
      (h.quotientAct_mapValue s₀ hs₀) A _ x).symm

end Linear

section Field

variable {k : Type u} [Field k] [CharZero k] {D E : _root_.CommHopfAlgCat.{u} k}
  {P : Type u} [AddCommGroup P] [Module k P] [Module.Finite k P]
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of k (SymmetricAlgebra k P)}

/-- **An extension of a linearly reductive group by a vector group splits** in characteristic
zero. If `1 → N → E → D → 1` is a short exact sequence of affine groups over a field of
characteristic zero, `D` is linearly reductive, and `N` is the vector group of a finite-dimensional
space `P`, then `E → D` has a section that is a homomorphism of affine groups, in coordinates a
morphism `q` with `p ≫ q = 𝟙 D`. -/
theorem exists_comp_eq_id_of_linearlyReductive (h : IsShortExact p i)
    (hD : linearlyReductiveCommHopfAlgProperty k D) : ∃ q : E ⟶ D, p ≫ q = 𝟙 D := by
  let := h.kernelComodule
  let s := h.regularVectorSection
  have hs := h.regularVectorSection_comp
  have hact := h.conjAct_eq_endOfPoint_kernelComodule s hs
  have hb := ((linearlyReductiveCommHopfAlgProperty_iff k D).mp
    hD).d_signedContractLast_sweedlerIntegral_of_cocycle (Module.Dual k P) 1
      (h.d_vectorFactorSet s hs hact)
  exact ⟨_, h.comp_correctedVectorSection s hs hact _ hb⟩

end Field

end TauCeti.CommHopfAlgCat.IsShortExact
