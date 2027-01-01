/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.WittGroup.Basic

/-!
# The Witt group of even forms is the zeroth short even L-group

Let `J` be a module with involution on `M` over a ring `R`. The zero-dimensional symmetric Poincaré
complex of a nonsingular symmetric form is even, that is its Wu class vanishes, exactly when the
form is even. This file proves that for an invertible coefficient the resulting homomorphism from
the Witt group of even forms to the short even L-group in dimension zero is an isomorphism

`W^ev(R; M) ≃ L^{short,ev}_0(R; M)`.

The two steps are those for the symmetric Witt group, with evenness added. The Poincaré pair on
`P → P ⧸ N` given by a Lagrangian `N` of an even form is even, because its target is concentrated in
degree `0`. Conversely, let the Poincaré complex of an even form `b` be the boundary of an even pair
`C ⟶ C'`. Then `b` becomes metabolic after adding the metabolic form of a pairing `-ω` on `D(C'_1)`,
and the diagonal values of `ω` are values of the relative Wu class of the pair, so that this
metabolic form is even.

**Dimension `-2`.** Ranicki defines his symmetric L-group in dimension `-2` with coefficients in `J`
as the short even L-group in dimension `0` for the sign twist `-J`. For the identity involution of
an invertible module over a Prüfer domain, for instance of a field or of `ℤ`, this is the Witt group
of alternating forms, and it vanishes. Over a field of characteristic two, for instance `𝔽₂`, the sign makes no difference,
and the short even L-group in dimension `0` for the identity involution vanishes as well.

## Main definitions

* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.toEvenShortSymmetricLGroup`: the homomorphism
  `W^ev(R; M) → L^{short,ev}_0(R; M)`.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.equivEvenShortSymmetricLGroup`: the
  isomorphism `W^ev(R; M) ≃ L^{short,ev}_0(R; M)` for an invertible coefficient.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isEven_toPoincareComplex_iff`: the Poincaré
  complex of a form is even if and only if the form is.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.toEvenShortSymmetricLGroup_surjective` and
  `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.toEvenShortSymmetricLGroup_injective`: for an
  invertible coefficient, the homomorphism is bijective.
* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.subsingleton_neg_trivial` and
  `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.subsingleton_trivial_of_two_eq_zero`: the
  vanishing over Prüfer domains.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Corollary 1.2.16, Definition 1.2.19 and Remarks 1.2.20–1.2.21.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

/-! ### Even forms and their Poincaré complexes -/

namespace NonsingularSymmetricForm

variable {X : J.NonsingularSymmetricForm}

/-- The Poincaré complex of a form is even if and only if the form is even. -/
@[simp]
theorem isEven_toPoincareComplex_iff : X.toPoincareComplex.IsEven ↔ X.IsEven := by
  rw [toPoincareComplex_def, SymmetricPoincareComplex.isEven_iff,
    NonsingularSymmetricForm.isEven_iff]
  -- The degrees in the definition of even complexes are casts of `0 : ℕ`, which are `0` by
  -- definition.
  exact SymmetricPoincareComplex.wuClass_ofForm_form_eq_zero_iff X.formTranspose_form

/-- The Poincaré complex of a metabolic even form is the boundary of an even Poincaré pair. -/
theorem IsMetabolic.exists_isEven_boundary_eq (h : IsMetabolic X) (hX : X.IsEven) :
    ∃ P : J.SymmetricPoincarePair 0, P.IsEven ∧ P.boundary = X.toPoincareComplex := by
  obtain ⟨P, hP, hP'⟩ := h.exists_boundary_eq
  exact ⟨P, (SymmetricPoincarePair.isEven_iff_isEven_boundary (hP' _ (by simp))).2
    (hP ▸ isEven_toPoincareComplex_iff.2 hX), hP⟩

end NonsingularSymmetricForm

/-! ### The comparison homomorphism -/

namespace EvenSymmetricWittGroup

open NonsingularSymmetricForm

variable (J) in
/-- **The comparison homomorphism** `W^ev(R; M) → L^{short,ev}_0(R; M)`, which sends the class of an
even form to the class of its zero-dimensional Poincaré complex. -/
def toEvenShortSymmetricLGroup : J.EvenSymmetricWittGroup →+ J.EvenShortSymmetricLGroup 0 :=
  lift (fun X hX ↦ .mk X.toPoincareComplex (isEven_toPoincareComplex_iff.2 hX))
    (fun X Y hX hY ↦ by
      rw [← EvenShortSymmetricLGroup.mk_orthogonalSum
        (SymmetricPoincareComplex.isEven_orthogonalSum_iff.2
          ⟨isEven_toPoincareComplex_iff.2 hX, isEven_toPoincareComplex_iff.2 hY⟩)]
      exact (EvenShortSymmetricLGroup.mk_eq_mk_of_isIsometric _
        (isIsometric_toPoincareComplex_orthogonalSum X Y)).symm)
    fun X hX h ↦ by
      obtain ⟨P, hP, hPX⟩ := h.exists_isEven_boundary_eq hX
      simp only [← hPX, EvenShortSymmetricLGroup.mk_boundary hP]

variable {X : J.NonsingularSymmetricForm}

/-- The comparison homomorphism sends the class of an even form to the class of its Poincaré
complex. -/
@[simp]
theorem toEvenShortSymmetricLGroup_mk (hX : X.IsEven) :
    toEvenShortSymmetricLGroup J (mk X hX) =
      .mk X.toPoincareComplex (isEven_toPoincareComplex_iff.2 hX) :=
  lift_mk ..

variable (J) in
/-- The comparison homomorphisms for even and for symmetric forms are compatible with forgetting
evenness. -/
theorem toShortSymmetricLGroup_comp_toEvenShortSymmetricLGroup :
    (EvenShortSymmetricLGroup.toShortSymmetricLGroup J 0).comp (toEvenShortSymmetricLGroup J) =
      (SymmetricWittGroup.toShortSymmetricLGroup J).comp (toSymmetricWittGroup J) := by
  ext X hX
  simp

/-- The comparison homomorphism is surjective if the second action of `J` identifies `R` with
`End_R(M)`: then every zero-dimensional Poincaré complex is that of a form. -/
theorem toEvenShortSymmetricLGroup_surjective (h : Function.Bijective J.secondAction) :
    Function.Surjective (toEvenShortSymmetricLGroup J) := fun x ↦ by
  induction x with | mk C hC =>
  obtain ⟨X, hX⟩ := exists_isIsometric_toPoincareComplex h C
  have hX' : X.IsEven := isEven_toPoincareComplex_iff.1 (hX.isEven_iff.2 hC)
  exact ⟨mk X hX', (toEvenShortSymmetricLGroup_mk hX').trans
    (EvenShortSymmetricLGroup.mk_eq_mk_of_isIsometric _ hX)⟩

/-- The comparison homomorphism is injective for an invertible coefficient. -/
theorem toEvenShortSymmetricLGroup_injective (hJ : J.IsInvertible) :
    Function.Injective (toEvenShortSymmetricLGroup J) := by
  -- An even form has zero class if its Poincaré complex is isometric to the boundary of an even
  -- pair.
  have key {X : J.NonsingularSymmetricForm} (hX : X.IsEven) {P : J.SymmetricPoincarePair 0}
      (hP : P.IsEven) (h : SymmetricPoincareComplex.IsIsometric X.toPoincareComplex P.boundary) :
      mk X hX = 0 :=
    have ⟨A, hA, hXA, hA'⟩ := exists_isMetabolic_orthogonalSum hJ P h
    (mk_eq_zero_iff hX).2 ⟨A, hA' hP, hA, hXA⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x with | mk X hX =>
  rw [toEvenShortSymmetricLGroup_mk, EvenShortSymmetricLGroup.mk_eq_zero_iff] at hx
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := hx
  obtain ⟨Y, hY⟩ := exists_isIsometric_toPoincareComplex hJ.bijective_secondAction P.boundary
  have hY' : Y.IsEven := isEven_toPoincareComplex_iff.1 (hY.isEven_iff.2 hP.boundary)
  have hXY := key (isEven_orthogonalSum_iff.2 ⟨hX, hY'⟩) hQ <|
    (isIsometric_toPoincareComplex_orthogonalSum X Y).symm.trans <|
      (SymmetricPoincareComplex.IsIsometric.orthogonalSum (.refl _) hY).trans hPQ
  rwa [mk_orthogonalSum, key hY' hP hY, add_zero] at hXY

/-- **The Witt group of even forms is the zeroth short even L-group**, for an invertible
coefficient: `W^ev(R; M) ≃ L^{short,ev}_0(R; M)`. -/
def equivEvenShortSymmetricLGroup (hJ : J.IsInvertible) :
    J.EvenSymmetricWittGroup ≃+ J.EvenShortSymmetricLGroup 0 :=
  .ofBijective (toEvenShortSymmetricLGroup J)
    ⟨toEvenShortSymmetricLGroup_injective hJ,
      toEvenShortSymmetricLGroup_surjective hJ.bijective_secondAction⟩

/-- The isomorphism `equivEvenShortSymmetricLGroup` is the comparison homomorphism. -/
@[simp]
theorem coe_equivEvenShortSymmetricLGroup (hJ : J.IsInvertible) :
    (equivEvenShortSymmetricLGroup hJ : J.EvenSymmetricWittGroup →+ _) =
      toEvenShortSymmetricLGroup J :=
  (rfl)

/-- The isomorphism sends the class of an even form to the class of its Poincaré complex. -/
@[simp]
theorem equivEvenShortSymmetricLGroup_mk (hJ : J.IsInvertible) (hX : X.IsEven) :
    equivEvenShortSymmetricLGroup hJ (mk X hX) =
      .mk X.toPoincareComplex (isEven_toPoincareComplex_iff.2 hX) := by
  rw [← AddMonoidHom.coe_ofClass (equivEvenShortSymmetricLGroup hJ),
    coe_equivEvenShortSymmetricLGroup, toEvenShortSymmetricLGroup_mk]

/-- The inverse of the isomorphism sends the class of the Poincaré complex of an even form to the
class of the form. -/
@[simp]
theorem equivEvenShortSymmetricLGroup_symm_mk (hJ : J.IsInvertible)
    (h : X.toPoincareComplex.IsEven) :
    (equivEvenShortSymmetricLGroup hJ).symm (.mk X.toPoincareComplex h) =
      mk X (isEven_toPoincareComplex_iff.1 h) := by
  rw [AddEquiv.symm_apply_eq, equivEvenShortSymmetricLGroup_mk]

end EvenSymmetricWittGroup

/-! ### Vanishing over Prüfer domains -/

namespace EvenShortSymmetricLGroup

variable (S : Type u) [CommRing S] [IsDomain S] [IsPruferDomain S]
  (N : Type v) [AddCommGroup N] [Module S N] [Module.Invertible S N]

/-- **The short even L-group in dimension zero for the sign twist of the identity involution** of an
invertible module **vanishes** over a Prüfer domain, for instance over a field or over `ℤ`. It is
Ranicki's symmetric L-group in dimension `-2` for the identity involution. -/
theorem subsingleton_neg_trivial : Subsingleton ((-(trivial S N)).EvenShortSymmetricLGroup 0) :=
  have := EvenSymmetricWittGroup.subsingleton_neg_trivial S N
  (EvenSymmetricWittGroup.equivEvenShortSymmetricLGroup
    ((isInvertible_neg _).2 (isInvertible_trivial S N))).symm.subsingleton

variable {S} in
/-- Over a Prüfer domain in which `2 = 0`, for instance over `𝔽₂`, the short even L-group in
dimension zero for the identity involution of an invertible module vanishes. -/
theorem subsingleton_trivial_of_two_eq_zero (h : (2 : S) = 0) :
    Subsingleton ((trivial S N).EvenShortSymmetricLGroup 0) :=
  neg_eq_self_of_two_eq_zero (J := trivial S N) h ▸ subsingleton_neg_trivial S N

end EvenShortSymmetricLGroup

end TauCeti.ModuleWithInvolution
