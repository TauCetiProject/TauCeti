/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion.MatrixMonoid
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Conjugation
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# The representation scheme as a closed subscheme of a space of matrices

Let `G = Spec A` be an affine group scheme over `k`, let `Γ` be a group with a finite generating
family `s : S → Γ`, and let `ψ` be a representation of `G` on `k ^ ν`. Each family `t : κ → Γ` gives
a morphism from the representation scheme `Hom(Γ, G)` to the affine space `Mat_ν ^ κ` of families of
matrices, `ρ ↦ (ψ(ρ(t c)))_c`. It is equivariant for conjugation on `Hom(Γ, G)` and simultaneous
conjugation on `Mat_ν ^ κ`.

If the matrix entries of `ψ` and their images under the antipode generate `A`, and the elements
`t c` generate `Γ` as a monoid, then this morphism is a closed immersion. In particular, a closed
immersion `G → GLₙ` gives the closed immersion `ρ ↦ (ρ(s i), ρ(s i)⁻¹)_i` of `Hom(Γ, G)` into the
affine space `(Mat_n × Mat_n) ^ S`. The coordinates of this space are indexed by
`(S ⊕ S) × Fin n × Fin n`: the first copy of `S` is for the matrices of the generators and the
second copy is for their inverses. The matrices of the generators alone do not give a closed
immersion in general: for `Γ = ℤ` and `G = GL₁` they give the open immersion of the multiplicative
group in the affine line.

As the rings are commutative, a morphism of affine schemes is a closed immersion exactly when the
homomorphism of coordinate rings is surjective, and the statements are in terms of coordinate rings.

## Main declarations

* `TauCeti.RepresentationScheme.matrixFamilyHom`: the coordinate map of `ρ ↦ (ψ(ρ(t c)))_c`.
* `TauCeti.RepresentationScheme.familyPointsEquiv_comp_matrixFamilyHom`: the morphism on points.
* `TauCeti.RepresentationScheme.conjugationCoactAlgHom_comp_matrixFamilyHom`,
  `TauCeti.RepresentationScheme.pointAct_comp_matrixFamilyHom`: equivariance, for the coactions and
  on points.
* `TauCeti.RepresentationScheme.matrixFamilyHom_surjective`: the closed immersion criterion.
* `TauCeti.RepresentationScheme.matrixEmbeddingCoordinateMap`: the coordinate map of
  `ρ ↦ (ρ(s i), ρ(s i)⁻¹)_i`, for a closed immersion of `G` into `GLₙ`.
* `TauCeti.RepresentationScheme.matrixEmbeddingCoordinateMap_surjective`: it is a closed immersion.

## References

* A. S. Sikora, *Character varieties*, Trans. Amer. Math. Soc. 364 (2012), 5173–5208, Lemma 26 (the
  universal representation algebra over `ℂ`).
-/

public section

noncomputable section

open TauCeti.MatrixMonoid WithConv
open scoped Pointwise TensorProduct

namespace TauCeti.RepresentationScheme

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
  {Γ S : Type*} [Group Γ] [DecidableEq S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤)

section Family

variable {κ ν : Type*} [Fintype ν] [DecidableEq ν] (ψ : coordinateBialgebra k ν →ₐc[k] A)
  (t : κ → Γ)

/-- The coordinate map of the morphism `ρ ↦ (ψ(ρ(t c)))_c` from the representation scheme to the
affine space `Mat_ν ^ κ`, for a representation `ψ` of `G` on `k ^ ν` and a family `t` of elements
of `Γ`. It gives the matrices of the universal homomorphism at the elements `t c`. -/
def matrixFamilyHom : MvPolynomial (κ × ν × ν) k →ₐ[k] RepresentationAlgebra k A s :=
  (familyPointsEquiv k κ ν _).symm fun c ↦ ψ.pointMatrix (universalHom k A hs (t c))

/-- The matrices of `matrixFamilyHom` are the matrices of the universal homomorphism. -/
@[simp]
theorem familyPointsEquiv_matrixFamilyHom (c : κ) :
    familyPointsEquiv k κ ν _ (matrixFamilyHom hs ψ t) c =
      ψ.pointMatrix (universalHom k A hs (t c)) :=
  congrFun (Equiv.apply_symm_apply _ _) c

/-- The coordinate map on a matrix entry. It is a pre-simp lemma, so that it applies before
`universalHom_apply_generator` rewrites the right side. -/
@[simp↓]
theorem matrixFamilyHom_X (c : κ) (i j : ν) :
    matrixFamilyHom hs ψ t (.X (c, i, j)) =
      (universalHom k A hs (t c)).ofConv (ψ (coordinateBialgebraAlgEquiv k ν (.X (i, j)))) := by
  rw [← familyPointsEquiv_apply_apply, familyPointsEquiv_matrixFamilyHom,
    BialgHom.pointMatrix_apply]

section Points

variable [Fintype S] {R : Type*} [CommSemiring R] [Algebra k R]

/-- **The morphism on points** sends a homomorphism `ρ : Γ →* G(R)` to the family of the matrices of
the elements `ρ (t c)`. -/
theorem familyPointsEquiv_comp_matrixFamilyHom (p : RepresentationAlgebra k A s →ₐ[k] R) (c : κ) :
    familyPointsEquiv k κ ν R (p.comp (matrixFamilyHom hs ψ t)) c =
      ψ.pointMatrix (homEquiv hs p (t c)) := by
  rw [familyPointsEquiv_comp, familyPointsEquiv_matrixFamilyHom, ← BialgHom.pointMatrix_mapValue,
    homEquiv_apply, MonoidHom.comp_apply]

/-- **Equivariance on points.** The morphism from the representation scheme to the families of
matrices takes conjugation to simultaneous conjugation. -/
theorem pointAct_comp_matrixFamilyHom (p : RepresentationAlgebra k A s →ₐ[k] R)
    (g : WithConv (A →ₐ[k] R)) :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    letI := (ψ.matrixConjugationAction κ).toComoduleAlgebra
    (p.pointAct g).comp (matrixFamilyHom hs ψ t) =
      (p.comp (matrixFamilyHom hs ψ t)).pointAct g := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  let := (ψ.matrixConjugationAction κ).toComoduleAlgebra
  refine (familyPointsEquiv k κ ν R).injective <| funext fun c ↦ ?_
  rw [BialgHom.familyPointsEquiv_pointAct, familyPointsEquiv_comp_matrixFamilyHom,
    familyPointsEquiv_comp_matrixFamilyHom, homEquiv_pointAct]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, map_mul]

/-- **Equivariance for the coactions.** The coordinate map from the families of matrices to the
representing algebra is a homomorphism of comodule algebras over `A`. -/
theorem conjugationCoactAlgHom_comp_matrixFamilyHom :
    (conjugationCoactAlgHom k A hs).comp (matrixFamilyHom hs ψ t) =
      (Algebra.TensorProduct.map (matrixFamilyHom hs ψ t) (AlgHom.id k A)).comp
        (ψ.matrixConjugationAction κ).coactAlgHom := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  let := (ψ.matrixConjugationAction κ).toComoduleAlgebra
  have h := pointAct_comp_matrixFamilyHom hs ψ t
    (Algebra.TensorProduct.includeLeft :
      RepresentationAlgebra k A s →ₐ[k] RepresentationAlgebra k A s ⊗[k] A)
    (toConv Algebra.TensorProduct.includeRight)
  rw [ComoduleAlgebra.pointAct_includeLeft_includeRight, conjugationComoduleAlgebra_coactAlgHom]
    at h
  rw [h, ← ComoduleAlgebra.NaturalAction.coactAlgHom_toComoduleAlgebra,
    ← ComoduleAlgebra.pointAct_includeLeft_includeRight, AlgHom.comp_pointAct,
    AlgHom.mapValue_apply, ofConv_toConv, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]

end Points

/-- If the family `t` generates `Γ` as a monoid, then the image of `matrixFamilyHom` contains the
values of the universal homomorphism at the matrix coefficients, for every element of `Γ`. -/
private theorem universalHom_apply_mem_range_matrixFamilyHom
    (ht : Submonoid.closure (Set.range t) = ⊤) (γ : Γ) (x : coordinateBialgebra k ν) :
    (universalHom k A hs γ).ofConv (ψ x) ∈ (matrixFamilyHom hs ψ t).range := by
  -- The points of `Mat_ν` with values in the image form a submonoid of the points with values in
  -- the representing algebra.
  let T : Submonoid Γ :=
    (MonoidHom.mrange (AlgHom.mapValue (H := coordinateBialgebra k ν)
      (matrixFamilyHom hs ψ t).range.val)).comap
      ((BialgHom.mapDomain ψ).comp (universalHom k A hs))
  have hT (δ : Γ) : δ ∈ T ↔ ∀ y, (universalHom k A hs δ).ofConv (ψ y) ∈
      (matrixFamilyHom hs ψ t).range := by
    refine (AlgHom.mem_mrange_mapValue_iff Subtype.val_injective).trans ?_
    simp only [Subalgebra.range_val, MonoidHom.comp_apply, BialgHom.mapDomain_apply_apply]
  refine (hT γ).mp ((ht ▸ Submonoid.closure_le.mpr ?_ : ⊤ ≤ T) (Submonoid.mem_top γ)) x
  rintro _ ⟨c, rfl⟩
  refine (hT _).mpr fun y ↦ ?_
  -- On the matrix entries, the universal matrix at `t c` is the image of the matrix `c` of
  -- coordinate functions.
  have h : (universalHom k A hs (t c)).ofConv.comp (ψ : coordinateBialgebra k ν →ₐ[k] A) =
      (matrixFamilyHom hs ψ t).comp
        (matrixToPoint (familyPointsEquiv k κ ν _ (.id k _) c)).ofConv :=
    coordinateBialgebra_algHom_ext k ν fun i j ↦ by simp
  exact ⟨_, (AlgHom.congr_fun h y).symm⟩

/-- **A closed immersion of the representation scheme into a space of matrices.** Let `ψ` be a
representation of `G` whose matrix coefficients generate the coordinate ring of `G`, together with
their images under the antipode. If the family `t` generates `Γ` as a monoid, then the morphism
`ρ ↦ (ψ(ρ(t c)))_c` is a closed immersion. -/
theorem matrixFamilyHom_surjective [Finite S]
    (hψ : Algebra.adjoin k (Set.range ψ ∪ HopfAlgebra.antipode k (A := A) '' Set.range ψ) = ⊤)
    (ht : Submonoid.closure (Set.range t) = ⊤) :
    Function.Surjective (matrixFamilyHom hs ψ t) := by
  refine (AlgHom.range_eq_top _).mp (eq_top_of_forall_universalHom_mem hs fun γ a ↦ ?_)
  have h : Algebra.adjoin k (Set.range ψ ∪ HopfAlgebra.antipode k (A := A) '' Set.range ψ) ≤
      (matrixFamilyHom hs ψ t).range.comap (universalHom k A hs γ).ofConv := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨x, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap]
      exact universalHom_apply_mem_range_matrixFamilyHom hs ψ t ht γ x
    · rw [SetLike.mem_coe, Subalgebra.mem_comap]
      have hx := universalHom_apply_mem_range_matrixFamilyHom hs ψ t ht γ⁻¹ x
      rwa [map_inv, algHom_inv_apply] at hx
  exact h (hψ ▸ Algebra.mem_top)

end Family

section ClosedImmersion

variable (e : GeneralLinear.ClosedImmersion k A)

/-- **The representation scheme as a space of tuples of matrices.** For a closed immersion of `G`
into `GLₙ`, the coordinate map of the morphism `ρ ↦ (ρ(s i), ρ(s i)⁻¹)_i` from `Hom(Γ, G)` to the
affine space `(Mat_n × Mat_n) ^ S`. The coordinates with index `Sum.inl i` are the entries of the
matrix of the generator `s i`, and those with index `Sum.inr i` are the entries of its inverse. -/
def matrixEmbeddingCoordinateMap :
    MvPolynomial ((S ⊕ S) × Fin e.dim × Fin e.dim) k →ₐ[k] RepresentationAlgebra k A s :=
  matrixFamilyHom hs e.matrixCoord (Sum.elim s fun i ↦ (s i)⁻¹)

/-- The map `matrixEmbeddingCoordinateMap` is the map `matrixFamilyHom` for the generators and
their inverses. So the equivariance results for `matrixFamilyHom` apply to it. -/
theorem matrixEmbeddingCoordinateMap_def :
    matrixEmbeddingCoordinateMap hs e =
      matrixFamilyHom hs e.matrixCoord (Sum.elim s fun i ↦ (s i)⁻¹) := (rfl)

/-- The coordinate map sends an entry of the matrix of the generator `s i` to the class of this
entry in the tensor factor `i`. -/
@[simp]
theorem matrixEmbeddingCoordinateMap_X_inl (i : S) (a b : Fin e.dim) :
    matrixEmbeddingCoordinateMap hs e (.X (.inl i, a, b)) =
      mk k A s (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : S ↦ A) i
        (e.coord (GeneralLinear.genericMatrix k e.dim a b))) := by
  rw [matrixEmbeddingCoordinateMap_def, matrixFamilyHom_X, Sum.elim_inl, e.matrixCoord_X,
    universalHom_apply_generator]

/-- The coordinate map sends an entry of the inverse of the matrix of the generator `s i` to the
class, in the tensor factor `i`, of the antipode of the same entry of the matrix. -/
@[simp]
theorem matrixEmbeddingCoordinateMap_X_inr (i : S) (a b : Fin e.dim) :
    matrixEmbeddingCoordinateMap hs e (.X (.inr i, a, b)) =
      mk k A s (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : S ↦ A) i
        (HopfAlgebra.antipode k (e.coord (GeneralLinear.genericMatrix k e.dim a b)))) := by
  rw [matrixEmbeddingCoordinateMap_def, matrixFamilyHom_X, Sum.elim_inr, e.matrixCoord_X, map_inv,
    algHom_inv_apply, universalHom_apply_generator]

/-- **The representation scheme is a closed subscheme of `(Mat_n × Mat_n) ^ S`**, by the matrices of
the generators and their inverses. -/
theorem matrixEmbeddingCoordinateMap_surjective [Finite S] :
    Function.Surjective (matrixEmbeddingCoordinateMap hs e) := by
  refine matrixFamilyHom_surjective hs _ _ e.adjoin_range_matrixCoord_union_antipode ?_
  rw [Set.Sum.elim_range, ← Set.inv_range, ← Subgroup.closure_toSubmonoid, hs,
    Subgroup.top_toSubmonoid]

variable [Fintype S] {R : Type*} [CommRing R] [Algebra k R]

/-- On points, the morphism with coordinate map `matrixEmbeddingCoordinateMap` sends a homomorphism
`ρ` to the matrices of the elements `ρ (s i)` in the first copy of `S`. -/
@[simp]
theorem familyPointsEquiv_comp_matrixEmbeddingCoordinateMap_inl
    (p : RepresentationAlgebra k A s →ₐ[k] R) (i : S) :
    familyPointsEquiv k _ _ R (p.comp (matrixEmbeddingCoordinateMap hs e)) (.inl i) =
      (e.onPoints R (homEquiv hs p (s i)) : Matrix (Fin e.dim) (Fin e.dim) R) := by
  rw [matrixEmbeddingCoordinateMap_def, familyPointsEquiv_comp_matrixFamilyHom, Sum.elim_inl,
    e.pointMatrix_matrixCoord]

/-- On points, the morphism with coordinate map `matrixEmbeddingCoordinateMap` sends a homomorphism
`ρ` to the inverses of the matrices of the elements `ρ (s i)` in the second copy of `S`. -/
@[simp]
theorem familyPointsEquiv_comp_matrixEmbeddingCoordinateMap_inr
    (p : RepresentationAlgebra k A s →ₐ[k] R) (i : S) :
    familyPointsEquiv k _ _ R (p.comp (matrixEmbeddingCoordinateMap hs e)) (.inr i) =
      ((e.onPoints R (homEquiv hs p (s i)))⁻¹ : Matrix (Fin e.dim) (Fin e.dim) R) := by
  rw [matrixEmbeddingCoordinateMap_def, familyPointsEquiv_comp_matrixFamilyHom, Sum.elim_inr,
    e.pointMatrix_matrixCoord, map_inv, map_inv, Matrix.coe_units_inv]

/-- **Equivariance of the closed immersion.** It takes conjugation by a point `g` of `G` to
simultaneous conjugation by the matrix of `g`. -/
theorem familyPointsEquiv_pointAct_comp_matrixEmbeddingCoordinateMap
    (p : RepresentationAlgebra k A s →ₐ[k] R) (g : WithConv (A →ₐ[k] R)) (c : S ⊕ S) :
    letI := conjugationComoduleAlgebra (k := k) (A := A) hs
    familyPointsEquiv k _ _ R ((p.pointAct g).comp (matrixEmbeddingCoordinateMap hs e)) c =
      ((e.onPoints R g)⁻¹ : Matrix (Fin e.dim) (Fin e.dim) R) *
        familyPointsEquiv k _ _ R (p.comp (matrixEmbeddingCoordinateMap hs e)) c *
        (e.onPoints R g).val := by
  let := conjugationComoduleAlgebra (k := k) (A := A) hs
  let := (e.matrixCoord.matrixConjugationAction (S ⊕ S)).toComoduleAlgebra
  rw [matrixEmbeddingCoordinateMap_def, pointAct_comp_matrixFamilyHom,
    BialgHom.familyPointsEquiv_pointAct, e.pointMatrix_matrixCoord, e.pointMatrix_matrixCoord,
    map_inv, Matrix.coe_units_inv]

end ClosedImmersion

end TauCeti.RepresentationScheme
