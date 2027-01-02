/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.VectorExtension

/-!
# A vector extension is a twisted product

Let `1 → V → G → Q → 1` be an extension of affine groups over a commutative ring `R` whose kernel
is the vector group `V = Spec (Sym P)` of a finite projective module `P`. On coordinate Hopf
algebras it is given by `p : O(Q) → O(G)` and `i : O(G) → Sym P`
(`TauCeti.CommHopfAlgCat.IsShortExact`), and the points of `V` over a commutative `R`-algebra `A`
are written in the tensor coordinates `A ⊗[R] P*` (`TauCeti.AdditiveGroup.tensorPointsMulEquiv`).
Let `s` be a regular section of `G → Q`, that is, a section of the underlying affine schemes; one
always exists (`TauCeti.CommHopfAlgCat.IsShortExact.regularVectorSection`).

This file identifies `G` with the product `V × Q`, as a scheme and as an extension. A point
`(x, g)` of `V × Q` corresponds to the point `i(x) · s(g)` of `G`.

* As a scheme, `G` is the product `V × Q`: the general isomorphism
  `CommHopfAlgCat.Hom.sectionProductAlgEquiv` of coordinate algebras
  `O(G) ≃ Sym P ⊗ O(Q)` induces the bijection of this file on points.
* The kernel is the set of points `(x, 1)`, and the quotient map is the second projection. The
  point `(x, 1)` is the image of `x + c(1, 1)` under the inclusion of `V`, for the factor set `c`
  below; it is the image of `x` when `s` preserves the identity.
* Suppose that `Q` acts linearly on `V` through a comodule structure on `P*` over `O(Q)`, in the
  sense that conjugation by a point `e` of `G` acts on `V` as the image of `e` in `Q` acts on
  `P*`. Then the group law of `G` is
  `(x, g) (y, j) = (x + g • y + c(g, j), g j)`,
  where `c` is the regular factor set `TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSet` of the
  section, an algebraic two-cocycle of `Q` with coefficients in `P*`
  (`TauCeti.CommHopfAlgCat.IsShortExact.hochschildDifferential_vectorFactorSet`). The inverse is
  `(x, g)⁻¹ = (-(g⁻¹ • (x + c(g, g⁻¹))), g⁻¹)` when `s` preserves the identity.

All identifications are natural in the value algebra `A`. The sign convention is the one of
`TauCeti.GroupExtension.factorSetFun`: `s(g) s(j) = i(c(g, j)) s(g j)`. A second regular section
`t(g) = i(a(g)) · s(g)` changes the coordinates by the shear `(x, g) ↦ (x + a(g), g)`.

The hypothesis on the conjugation action is stated as in
`TauCeti.CommHopfAlgCat.IsShortExact.hochschildDifferential_vectorFactorSet`; the lemma
`conjAct_vectorPointsExtension` of the same namespace derives it from the elementwise formula
`e · i(x) · e⁻¹ = i(π(e) • x)`.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsShortExact.vectorProductPointsEquiv`: the bijection
  `(A ⊗[R] P*) × Q(A) ≃ G(A)`, `(x, g) ↦ i(x) · s(g)`.
* `vectorProductPointsEquiv_eq_toConv_comp_sectionProductAlgHom` in the same namespace: the
  bijection is induced by the isomorphism of schemes `V × Q ≅ G`.
* `TauCeti.CommHopfAlgCat.IsShortExact.mapValue_vectorProductPointsEquiv`: naturality in `A`.
* `TauCeti.CommHopfAlgCat.IsShortExact.vectorProductPointsEquiv_mul_vectorProductPointsEquiv`:
  **the twisted product law.**
* `TauCeti.CommHopfAlgCat.IsShortExact.vectorProductPointsEquiv_eq_of_mapDomain_mul_eq`: the
  change of coordinates between two regular sections.
* `TauCeti.CommHopfAlgCat.IsShortExact.vectorProductPointsEquiv_one_right_eq_inl` and
  `TauCeti.CommHopfAlgCat.IsShortExact.vectorPointsExtension_inl_eq_vectorProductPointsEquiv`:
  the kernel in product coordinates, for a regular section that need not preserve the identity.
* `TauCeti.CommHopfAlgCat.IsShortExact.mapDomain_vectorProductPointsEquiv_of_comp_eq`: a
  morphism of extensions that carries one regular section to another is the identity in their
  product coordinates.
* `TauCeti.CommHopfAlgCat.IsShortExact.vectorProductPointsEquiv_zero_one` and
  `TauCeti.CommHopfAlgCat.IsShortExact.inv_vectorProductPointsEquiv`: the identity and the
  inverse in product coordinates.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§15.9–15.10.
* G. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §§2.2–2.3 and §4.4.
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

/-- **Product coordinates on a vector extension.** For an extension `1 → V → G → Q → 1` by the
vector group `V = Spec (Sym P)` with a regular section `s`, the points of `G` over a commutative
algebra `A` are the pairs of a vector `x` in `A ⊗[R] P*` and a point `g` of `Q`, through
`(x, g) ↦ i(x) · s(g)`. This is a bijection of sets; the group law it transports is the twisted
product law
`TauCeti.CommHopfAlgCat.IsShortExact.vectorProductPointsEquiv_mul_vectorProductPointsEquiv`. -/
noncomputable def vectorProductPointsEquiv (A : CommAlgCat.{u} R) :
    (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A) ≃ WithConv (E →ₐ[R] A) :=
  (Equiv.prodCongr (Multiplicative.ofAdd.trans (AdditiveGroup.tensorPointsMulEquiv P A).toEquiv)
    (Equiv.refl _)).trans (i.sectionProductPointsEquiv h.kerOfSurjective_eq_kernelHopfIdeal s hs A)

/-- The point with product coordinates `(x, g)` is `i(x) · s(g)`. -/
theorem vectorProductPointsEquiv_apply (A : CommAlgCat.{u} R)
    (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    h.vectorProductPointsEquiv s hs A q =
      (h.vectorPointsExtension s hs A).inl (Multiplicative.ofAdd q.1) *
        h.vectorPointsSection s hs A q.2 := by
  -- Unfold the composite of equivalences defining the product coordinates, one layer at a time.
  rw [vectorProductPointsEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, Equiv.refl_apply,
    i.sectionProductPointsEquiv_apply, vectorPointsExtension_inl, vectorPointsSection_apply]

/-- The isomorphism of schemes `V × Q ≅ G` of `CommHopfAlgCat.Hom.sectionProductAlgEquiv`, with
coordinate map `i.sectionProductAlgHom s`, induces the product coordinates on points. -/
theorem vectorProductPointsEquiv_eq_toConv_comp_sectionProductAlgHom (A : CommAlgCat.{u} R)
    (x : A ⊗[R] Module.Dual R P) (g : WithConv (D →ₐ[R] A)) :
    h.vectorProductPointsEquiv s hs A (x, g) =
      toConv ((Algebra.TensorProduct.productMap
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)).ofConv g.ofConv).comp
          (i.sectionProductAlgHom s)) := by
  rw [vectorProductPointsEquiv_apply, vectorPointsExtension_inl, vectorPointsSection_apply]
  exact (i.toConv_productMap_comp_sectionProductAlgHom s _ _).symm

/-- The quotient map is the second projection in product coordinates. -/
@[simp]
theorem vectorProductPointsEquiv_symm_apply_snd (A : CommAlgCat.{u} R)
    (e : WithConv (E →ₐ[R] A)) :
    ((h.vectorProductPointsEquiv s hs A).symm e).2 = BialgHom.mapDomain p.hom e := by
  simp only [vectorProductPointsEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_snd, Equiv.refl_symm, Equiv.refl_apply,
    i.sectionProductPointsEquiv_symm_apply_snd]

/-- The quotient map sends the point with product coordinates `(x, g)` to `g`. -/
theorem mapDomain_hom_vectorProductPointsEquiv (A : CommAlgCat.{u} R)
    (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain p.hom (h.vectorProductPointsEquiv s hs A q) = q.2 := by
  rw [← h.vectorProductPointsEquiv_symm_apply_snd s hs, Equiv.symm_apply_apply]

/-- The vector coordinate `x` of a point `e` of a vector extension is determined by
`i(x) = e · s(π(e))⁻¹`, where `π` is the quotient map. -/
theorem inl_vectorProductPointsEquiv_symm_apply_fst (A : CommAlgCat.{u} R)
    (e : WithConv (E →ₐ[R] A)) :
    (h.vectorPointsExtension s hs A).inl
        (Multiplicative.ofAdd ((h.vectorProductPointsEquiv s hs A).symm e).1) =
      e * (h.vectorPointsSection s hs A (BialgHom.mapDomain p.hom e))⁻¹ := by
  have he := (h.vectorProductPointsEquiv s hs A).apply_symm_apply e
  rw [vectorProductPointsEquiv_apply, vectorProductPointsEquiv_symm_apply_snd] at he
  rw [eq_mul_inv_iff_mul_eq, he]

/-- Product coordinates on a vector extension are natural in the value algebra. -/
theorem mapValue_vectorProductPointsEquiv {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    AlgHom.mapValue φ.hom (h.vectorProductPointsEquiv s hs A q) =
      h.vectorProductPointsEquiv s hs B
        (LinearMap.rTensor (Module.Dual R P) φ.hom.toLinearMap q.1, AlgHom.mapValue φ.hom q.2) := by
  rw [vectorProductPointsEquiv_apply, vectorProductPointsEquiv_apply, map_mul,
    h.mapValue_vectorPointsExtension_inl s hs φ, h.mapValue_vectorPointsSection s hs φ]

/-- The point with product coordinates `(x, 1)` lies in the kernel: it is the image of
`x + c(1, 1)`, where `c` is the regular factor set of the section. The regular section need not
preserve the identity. -/
theorem vectorProductPointsEquiv_one_right_eq_inl (A : CommAlgCat.{u} R)
    (x : A ⊗[R] Module.Dual R P) :
    h.vectorProductPointsEquiv s hs A (x, 1) =
      (h.vectorPointsExtension s hs A).inl (Multiplicative.ofAdd
        (x + Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] A)).ofConv
          (1 : WithConv (D →ₐ[R] A)).ofConv (h.vectorFactorSet s hs))) := by
  rw [vectorProductPointsEquiv_apply, ofAdd_add, map_mul,
    h.pointTwoCochain_vectorFactorSet s hs A 1 1, ofAdd_toAdd,
    GroupExtension.inl_factorSetFun_one_one]

/-- The point `x` of the kernel has product coordinates `(x - c(1, 1), 1)`, where `c` is the
regular factor set of the section. The regular section need not preserve the identity. -/
theorem vectorPointsExtension_inl_eq_vectorProductPointsEquiv (A : CommAlgCat.{u} R)
    (x : A ⊗[R] Module.Dual R P) :
    (h.vectorPointsExtension s hs A).inl (Multiplicative.ofAdd x) =
      h.vectorProductPointsEquiv s hs A
        (x - Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] A)).ofConv
          (1 : WithConv (D →ₐ[R] A)).ofConv (h.vectorFactorSet s hs), 1) := by
  rw [vectorProductPointsEquiv_one_right_eq_inl, sub_add_cancel]

/-- The points of the kernel have product coordinates `(x, 1)`, when the regular section
preserves the identity. -/
theorem vectorProductPointsEquiv_one_right
    (hunit : (Bialgebra.counitAlgHom R D).comp s = Bialgebra.counitAlgHom R E)
    (A : CommAlgCat.{u} R) (x : A ⊗[R] Module.Dual R P) :
    h.vectorProductPointsEquiv s hs A (x, 1) =
      (h.vectorPointsExtension s hs A).inl (Multiplicative.ofAdd x) := by
  rw [vectorProductPointsEquiv_one_right_eq_inl,
    h.pointTwoCochain_vectorFactorSet_one_left s hs hunit A 1, add_zero]

/-- The values of the regular section have product coordinates `(0, g)`. -/
theorem vectorProductPointsEquiv_zero_left (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    h.vectorProductPointsEquiv s hs A (0, g) = h.vectorPointsSection s hs A g := by
  rw [vectorProductPointsEquiv_apply, ofAdd_zero, map_one, one_mul]

/-- The regular section itself is the point with product coordinates `(0, id)`, over the
coordinate algebra of the quotient. -/
theorem vectorProductPointsEquiv_zero_toConv_id :
    h.vectorProductPointsEquiv s hs (CommAlgCat.of R D) (0, toConv (AlgHom.id R D)) = toConv s := by
  rw [vectorProductPointsEquiv_zero_left, vectorPointsSection_apply, ofConv_toConv,
    AlgHom.id_comp]

/-- The identity of a vector extension has product coordinates `(0, 1)`, when the regular section
preserves the identity. -/
theorem vectorProductPointsEquiv_zero_one
    (hunit : (Bialgebra.counitAlgHom R D).comp s = Bialgebra.counitAlgHom R E)
    (A : CommAlgCat.{u} R) : h.vectorProductPointsEquiv s hs A (0, 1) = 1 := by
  rw [vectorProductPointsEquiv_zero_left, h.vectorPointsSection_one s hs hunit A]

/-- **Change of regular section.** If a second regular section `t` differs from `s` by a regular
one-cochain `a` with values in the kernel, `t(g) = i(a(g)) · s(g)`, then the product coordinates
of the two sections differ by the shear `(x, g) ↦ (x + a(g), g)`. Any two regular sections are
related in this way (`exists_mapDomain_mul_eq_of_comp_eq_id` in this namespace). -/
theorem vectorProductPointsEquiv_eq_of_mapDomain_mul_eq {t : E →ₐ[R] D}
    (ht : t.comp p.hom.toAlgHom = AlgHom.id R D) (a : Module.Dual R P ⊗[R] D)
    (ha : ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
        toConv (g.ofConv.comp s) = toConv (g.ofConv.comp t))
    (A : CommAlgCat.{u} R) (x : A ⊗[R] Module.Dual R P) (g : WithConv (D →ₐ[R] A)) :
    h.vectorProductPointsEquiv t ht A (x, g) =
      h.vectorProductPointsEquiv s hs A
        (x + Comodule.pointCochain (Module.Dual R P) g.ofConv a, g) := by
  simp only [vectorProductPointsEquiv_apply, vectorPointsExtension_inl,
    vectorPointsSection_apply, ← ha A g, ofAdd_add, map_mul, mul_assoc]

/-- **A morphism of vector extensions in product coordinates.** A morphism `φ` between two
extensions of the same affine group by the same vector group that commutes with the kernel
inclusions and carries a regular section `s'` of the second extension to the regular section `s`
of the first is, on points, the identity in the product coordinates of the two sections. -/
theorem mapDomain_vectorProductPointsEquiv_of_comp_eq {E' : _root_.CommHopfAlgCat.{u} R}
    {p' : D ⟶ E'} {i' : E' ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R P)}
    (h' : IsShortExact p' i') (φ : E ⟶ E') (hi : φ ≫ i' = i) (s' : E' →ₐ[R] D)
    (hs' : s'.comp p'.hom.toAlgHom = AlgHom.id R D) (hss : s'.comp φ.hom.toAlgHom = s)
    (A : CommAlgCat.{u} R) (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain φ.hom (h'.vectorProductPointsEquiv s' hs' A q) =
      h.vectorProductPointsEquiv s hs A q := by
  rw [vectorProductPointsEquiv_apply, vectorProductPointsEquiv_apply, map_mul,
    h.mapDomain_vectorPointsExtension_inl_of_comp_eq s hs h' φ hi s' hs',
    h.mapDomain_vectorPointsSection_of_comp_eq s hs h' φ s' hs' hss]

section LinearAction

variable [Comodule R D (Module.Dual R P)]
  (hact : ∀ (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A))
    (x : A ⊗[R] Module.Dual R P),
    (h.vectorPointsExtension s hs A).conjAct e (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P)
          ((h.vectorPointsExtension s hs A).rightHom e).ofConv x))

include hact

/-- **A vector extension is a twisted product.** In the product coordinates of a regular section,
the group law of an extension `1 → V → G → Q → 1` by a vector group on which `Q` acts linearly is
`(x, g) (y, j) = (x + g • y + c(g, j), g j)`, where `c` is the regular factor set of the
section. -/
theorem vectorProductPointsEquiv_mul_vectorProductPointsEquiv (A : CommAlgCat.{u} R)
    (x y : A ⊗[R] Module.Dual R P) (g j : WithConv (D →ₐ[R] A)) :
    h.vectorProductPointsEquiv s hs A (x, g) * h.vectorProductPointsEquiv s hs A (y, j) =
      h.vectorProductPointsEquiv s hs A
        (x + Comodule.endOfPoint (Module.Dual R P) g.ofConv y +
          Comodule.pointTwoCochain (Module.Dual R P) g.ofConv j.ofConv (h.vectorFactorSet s hs),
          g * j) := by
  simp only [vectorProductPointsEquiv_apply]
  rw [GroupExtension.Section.inl_mul_section_mul_inl_mul_section, hact,
    GroupExtension.Section.rightHom_section,
    h.pointTwoCochain_vectorFactorSet s hs A g j, ofAdd_add, ofAdd_add, ofAdd_toAdd]

/-- The inverse of a point of a vector extension in product coordinates:
`(x, g)⁻¹ = (-(g⁻¹ • (x + c(g, g⁻¹))), g⁻¹)`, when the regular section preserves the identity. -/
theorem inv_vectorProductPointsEquiv
    (hunit : (Bialgebra.counitAlgHom R D).comp s = Bialgebra.counitAlgHom R E)
    (A : CommAlgCat.{u} R) (x : A ⊗[R] Module.Dual R P) (g : WithConv (D →ₐ[R] A)) :
    (h.vectorProductPointsEquiv s hs A (x, g))⁻¹ =
      h.vectorProductPointsEquiv s hs A
        (-Comodule.endOfPoint (Module.Dual R P) g⁻¹.ofConv
          (x + Comodule.pointTwoCochain (Module.Dual R P) g.ofConv g⁻¹.ofConv
            (h.vectorFactorSet s hs)), g⁻¹) := by
  -- `g • (g⁻¹ • z) = z`, because the points of `Q` act through a representation.
  have hg (z : A ⊗[R] Module.Dual R P) :
      Comodule.endOfPoint (Module.Dual R P) g.ofConv
        (Comodule.endOfPoint (Module.Dual R P) g⁻¹.ofConv z) = z := by
    simp only [← Comodule.pointsRepresentation_apply, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self]
  -- The right-hand side is a right inverse, by the twisted product law.
  refine inv_eq_of_mul_eq_one_right ?_
  rw [h.vectorProductPointsEquiv_mul_vectorProductPointsEquiv s hs hact,
    ← h.vectorProductPointsEquiv_zero_one s hs hunit A]
  refine congrArg _ (congrArg₂ Prod.mk ?_ (mul_inv_cancel g))
  rw [map_neg, hg]
  abel

end LinearAction

end TauCeti.CommHopfAlgCat.IsShortExact
