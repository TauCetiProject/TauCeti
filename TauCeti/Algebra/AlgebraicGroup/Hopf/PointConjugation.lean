/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Conjugation by a rational point

A rational point `g` of an affine group scheme acts on the group by the inner automorphism
`x ↦ g * x * g⁻¹`. Contravariantly, this file constructs the corresponding automorphism of
the coordinate Hopf algebra. Its characteristic lemma describes precomposition on points, and
the bialgebra structure records that inner automorphisms are group homomorphisms.

This is the coordinate-algebra operation needed to formulate conjugacy of closed subgroup
schemes, in particular conjugacy of Borel subgroups and maximal tori.

## Main declarations

* `TauCeti.HopfAlgebra.pointConjugationBialgEquiv`: the coordinate Hopf-algebra automorphism
  induced by conjugation by a rational point.
* `TauCeti.HopfAlgebra.mapDomain_pointConjugationBialgEquiv`: its action on arbitrary
  algebra-valued points is group-theoretic conjugation.
* `TauCeti.HopfAlgebra.toConv_comp_pointConjugationBialgEquiv`: composing a homomorphism with it
  conjugates the homomorphism.
* `TauCeti.HopfAlgebra.commute_mapValue_iff_comp_pointConjugationAlgHom_eq`: a rational point
  commutes with an algebra-valued point exactly when conjugation by it fixes that point.
* `TauCeti.HopfAlgebra.comp_pointConjugationAlgHom_eq_symm_comp`: an intertwining equation for
  inverse conjugation by `g` gives the inverse equation for conjugation by `g`.
* `TauCeti.HopfAlgebra.IsCentralPoint.comp_pointConjugationAlgHom_eq_self`: a central
  algebra-valued point is unchanged by conjugation.
* `TauCeti.HopfAlgebra.IsCentralPoint.comp_pointConjugationBialgEquiv_eq_self` and
  `TauCeti.HopfAlgebra.isCentralPoint_comp_pointConjugationBialgEquiv_iff`: conjugation fixes the
  central homomorphisms, and a conjugate of a homomorphism is central exactly when it is.
* `TauCeti.HopfAlgebra.pointConjugationFiniteTypeIso`: the same automorphism as an isomorphism
  in the category of finite-type commutative Hopf algebras.

* `LinearMap.apply_pointConjugationAlgHom`: evaluation of point conjugation as contraction of the
  universal conjugation tensor.

## References

* J. S. Milne, *Algebraic Groups* (2017), Sections 3.5 and 10.20.
* T. A. Springer, *Linear Algebraic Groups*, Section 6.2.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v w

variable {R : Type u} [CommSemiring R]
variable {H : Type v} [CommSemiring H] [_root_.HopfAlgebra R H]

/-- Pullback on the coordinate algebra by conjugation by an `R`-valued point. -/
noncomputable def pointConjugationAlgHom (g : WithConv (H →ₐ[R] R)) : H →ₐ[R] H :=
  (Algebra.TensorProduct.productMap
      (AlgHom.mapValue (H := H) (Algebra.ofId R H) g).ofConv
      (AlgHom.id R H)).comp
    (conjugationAlgHom (R := R) (H := H))

/-- Point conjugation is the specialization of the universal conjugation morphism at the
conjugating rational point. -/
theorem toConv_pointConjugationAlgHom (g : WithConv (H →ₐ[R] R)) :
    WithConv.toConv (pointConjugationAlgHom g) =
      AlgHom.mapValue (H := H) (Algebra.ofId R H) g *
        WithConv.toConv (AlgHom.id R H) *
        (AlgHom.mapValue (H := H) (Algebra.ofId R H) g)⁻¹ := by
  rw [pointConjugationAlgHom, productMap_comp_conjugationAlgHom]

/-- Precomposition by point conjugation is group-theoretic conjugation by the corresponding
constant point. -/
theorem comp_pointConjugationAlgHom {A : Type w} [CommSemiring A] [Algebra R A]
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    WithConv.toConv (x.ofConv.comp (pointConjugationAlgHom g)) =
      AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ := by
  have hmapValue : AlgHom.mapValue (H := H) x.ofConv
      (WithConv.toConv (pointConjugationAlgHom g)) =
      WithConv.toConv (x.ofConv.comp (pointConjugationAlgHom g)) := by
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv]
  rw [← hmapValue, toConv_pointConjugationAlgHom, map_mul, map_mul, map_inv]
  rw [AlgHom.mapValue_mapValue_ofId]
  simp [AlgHom.mapValue_apply]

/-- A rational point `g` commutes with an `A`-valued point `x` exactly when conjugation by `g` fixes
`x`. -/
theorem commute_mapValue_iff_comp_pointConjugationAlgHom_eq {A : Type w} [CommSemiring A]
    [Algebra R A] {g : WithConv (H →ₐ[R] R)} {x : WithConv (H →ₐ[R] A)} :
    Commute (AlgHom.mapValue (H := H) (Algebra.ofId R A) g) x ↔
      x.ofConv.comp (pointConjugationAlgHom g) = x.ofConv := by
  rw [← WithConv.toConv_injective.eq_iff, comp_pointConjugationAlgHom, WithConv.toConv_ofConv,
    mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- On rational points, precomposition by point conjugation is conjugation by `g` in the group
of rational points. -/
theorem comp_pointConjugationAlgHom_self (g x : WithConv (H →ₐ[R] R)) :
    WithConv.toConv (x.ofConv.comp (pointConjugationAlgHom g)) = g * x * g⁻¹ := by
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
    comp_pointConjugationAlgHom g x

/-- Conjugation by the identity point is the identity coordinate map. -/
@[simp]
theorem pointConjugationAlgHom_one :
    pointConjugationAlgHom (1 : WithConv (H →ₐ[R] R)) = AlgHom.id R H := by
  apply WithConv.toConv_injective
  rw [toConv_pointConjugationAlgHom,
    map_one (AlgHom.mapValue (H := H) (Algebra.ofId R H))]
  simp

/-- Coordinate maps for point conjugation compose in the order forced by contravariance. -/
theorem pointConjugationAlgHom_mul (g h : WithConv (H →ₐ[R] R)) :
    pointConjugationAlgHom (g * h) =
      (pointConjugationAlgHom h).comp (pointConjugationAlgHom g) := by
  apply WithConv.toConv_injective
  rw [comp_pointConjugationAlgHom]
  rw [toConv_pointConjugationAlgHom (g * h), toConv_pointConjugationAlgHom h]
  rw [map_mul (AlgHom.mapValue (H := H) (Algebra.ofId R H))]
  simp only [mul_inv_rev, mul_assoc]

/-- Conjugation by a rational point followed by conjugation by its inverse is the identity
coordinate map. -/
@[simp]
theorem pointConjugationAlgHom_inv_comp_pointConjugationAlgHom (g : WithConv (H →ₐ[R] R)) :
    (pointConjugationAlgHom g⁻¹).comp (pointConjugationAlgHom g) = AlgHom.id R H := by
  rw [← pointConjugationAlgHom_mul, mul_inv_cancel, pointConjugationAlgHom_one]

/-- Conjugation by the inverse of a rational point followed by conjugation by the point is the
identity coordinate map. -/
@[simp]
theorem pointConjugationAlgHom_comp_pointConjugationAlgHom_inv (g : WithConv (H →ₐ[R] R)) :
    (pointConjugationAlgHom g).comp (pointConjugationAlgHom g⁻¹) = AlgHom.id R H := by
  rw [← pointConjugationAlgHom_mul, inv_mul_cancel, pointConjugationAlgHom_one]

/-- Conjugating a function by a rational point and then by its inverse recovers the function. -/
@[simp]
theorem pointConjugationAlgHom_inv_apply_pointConjugationAlgHom (g : WithConv (H →ₐ[R] R))
    (x : H) : pointConjugationAlgHom g⁻¹ (pointConjugationAlgHom g x) = x :=
  AlgHom.congr_fun (pointConjugationAlgHom_inv_comp_pointConjugationAlgHom g) x

/-- Conjugating a function by the inverse of a rational point and then by the point recovers the
function. -/
@[simp]
theorem pointConjugationAlgHom_apply_pointConjugationAlgHom_inv (g : WithConv (H →ₐ[R] R))
    (x : H) : pointConjugationAlgHom g (pointConjugationAlgHom g⁻¹ x) = x :=
  AlgHom.congr_fun (pointConjugationAlgHom_comp_pointConjugationAlgHom_inv g) x

/-- If inverse conjugation by `g` carries an algebra map `ρ` out of `H` to `e ∘ π`, for an algebra
map `π` out of `H` and an isomorphism `e` of the targets, then conjugation by `g` carries `π` to
`e⁻¹ ∘ ρ`. For `ρ = π` this is about an automorphism of the target of `π`. -/
theorem comp_pointConjugationAlgHom_eq_symm_comp {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (π : H →ₐ[R] A) {ρ : H →ₐ[R] B} (g : WithConv (H →ₐ[R] R))
    (e : A ≃ₐ[R] B) (hg : ρ.comp (pointConjugationAlgHom g⁻¹) = e.toAlgHom.comp π) :
    π.comp (pointConjugationAlgHom g) = e.symm.toAlgHom.comp ρ := by
  -- Precomposing `hg` with conjugation by `g` gives `ρ = e ∘ (π ∘ conj g)`.
  have hπ := congrArg (·.comp (pointConjugationAlgHom g)) hg
  simp only [AlgHom.comp_assoc, pointConjugationAlgHom_inv_comp_pointConjugationAlgHom,
    AlgHom.comp_id] at hπ
  refine AlgHom.ext fun x ↦ e.injective ?_
  simpa using (AlgHom.congr_fun hπ x).symm

private theorem pointConjugationAlgHom_bijective (g : WithConv (H →ₐ[R] R)) :
    Function.Bijective (pointConjugationAlgHom g) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨pointConjugationAlgHom g⁻¹, pointConjugationAlgHom_inv_apply_pointConjugationAlgHom g,
      pointConjugationAlgHom_apply_pointConjugationAlgHom_inv g⟩

private theorem counit_comp_pointConjugationAlgHom (g : WithConv (H →ₐ[R] R)) :
    (Bialgebra.counitAlgHom R H).comp (pointConjugationAlgHom g) =
      Bialgebra.counitAlgHom R H := by
  apply WithConv.toConv_injective
  rw [comp_pointConjugationAlgHom, Bialgebra.toConv_counitAlgHom, mul_one, mul_inv_cancel]

private theorem map_comp_comul_pointConjugationAlgHom
    (g : WithConv (H →ₐ[R] R)) :
    (Algebra.TensorProduct.map (pointConjugationAlgHom g)
        (pointConjugationAlgHom g)).comp (Bialgebra.comulAlgHom R H) =
      (Bialgebra.comulAlgHom R H).comp (pointConjugationAlgHom g) := by
  apply WithConv.toConv_injective
  rw [AlgHom.toConv_comp_comulAlgHom, comp_pointConjugationAlgHom,
    Bialgebra.comulPoint_eq_include_mul]
  rw [Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight,
    comp_pointConjugationAlgHom
      (x := WithConv.toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)),
    comp_pointConjugationAlgHom
      (x := WithConv.toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H))]
  -- Both sides are now conjugates in the convolution group of `H ⊗[R] H`-valued points, and
  -- conjugation distributes over the convolution product.
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Conjugation by a rational point as a bialgebra automorphism of the coordinate Hopf algebra. -/
noncomputable def pointConjugationBialgEquiv (g : WithConv (H →ₐ[R] R)) :
    H ≃ₐc[R] H :=
  BialgEquiv.ofBijective
    (BialgHom.ofAlgHom (pointConjugationAlgHom g)
      (counit_comp_pointConjugationAlgHom g)
      (map_comp_comul_pointConjugationAlgHom g))
    (pointConjugationAlgHom_bijective g)

/-- The bialgebra equivalence underlying point conjugation has the expected algebra map. -/
@[simp]
theorem pointConjugationBialgEquiv_toAlgHom (g : WithConv (H →ₐ[R] R)) :
    ((pointConjugationBialgEquiv g).toBialgHom : H →ₐ[R] H) =
      pointConjugationAlgHom g := by
  rfl

/-- Conjugation by the unit is the identity. -/
@[simp]
theorem pointConjugationBialgEquiv_one :
    pointConjugationBialgEquiv (1 : WithConv (H →ₐ[R] R)) = .refl R H :=
  BialgEquiv.toBialgHom_injective <| BialgHom.coe_toAlgHom_injective <| by
    rw [pointConjugationBialgEquiv_toAlgHom, pointConjugationAlgHom_one, BialgEquiv.refl_toBialgHom,
      BialgHom.id_toAlgHom]

/-- The bialgebra homomorphism underlying point conjugation is surjective. -/
theorem pointConjugationBialgEquiv_surjective (g : WithConv (H →ₐ[R] R)) :
    Function.Surjective (pointConjugationBialgEquiv g).toBialgHom := by
  simpa only [BialgEquiv.coe_toBialgHom] using
    EquivLike.surjective (pointConjugationBialgEquiv g)

/-- Pulling back an algebra-valued point by the bialgebra automorphism of point conjugation
conjugates it by the corresponding constant point. -/
theorem mapDomain_pointConjugationBialgEquiv {A : Type w} [CommSemiring A] [Algebra R A]
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain (A := A) (pointConjugationBialgEquiv g).toBialgHom x =
      AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
        (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ := by
  rw [BialgHom.mapDomain_apply]
  exact comp_pointConjugationAlgHom g x

/-- Composing a homomorphism of affine groups with conjugation by a rational point conjugates the
homomorphism by that point. -/
theorem toConv_comp_pointConjugationBialgEquiv {B : Type w} [CommSemiring B] [Bialgebra R B]
    (φ : H →ₐc[R] B) (g : WithConv (H →ₐ[R] R)) :
    WithConv.toConv (φ.comp (pointConjugationBialgEquiv g).toBialgHom).toAlgHom =
      AlgHom.mapValue (H := H) (Algebra.ofId R B) g * WithConv.toConv φ.toAlgHom *
        (AlgHom.mapValue (H := H) (Algebra.ofId R B) g)⁻¹ := by
  rw [← BialgHom.mapDomain_toConv_toAlgHom, mapDomain_pointConjugationBialgEquiv]

/-- On rational points, pulling back by the bialgebra automorphism of point conjugation is
conjugation by `g` in the group of rational points. -/
theorem mapDomain_pointConjugationBialgEquiv_self (g x : WithConv (H →ₐ[R] R)) :
    BialgHom.mapDomain (pointConjugationBialgEquiv g).toBialgHom x = g * x * g⁻¹ := by
  rw [BialgHom.mapDomain_apply]
  exact comp_pointConjugationAlgHom_self g x

/-- **A central point is unchanged by conjugation** by a rational point `g`. Here `π` is a central
point with values in any commutative algebra, for instance the coordinate map of a central
homomorphism to `Spec H`. -/
theorem IsCentralPoint.comp_pointConjugationAlgHom_eq_self {R : Type u} [CommRing R] {H : Type v}
    [CommRing H] [_root_.HopfAlgebra R H] {A : Type w} [CommRing A] [Algebra R A] {π : H →ₐ[R] A}
    (hπ : IsCentralPoint (WithConv.toConv π)) (g : WithConv (H →ₐ[R] R)) :
    π.comp (pointConjugationAlgHom g) = π :=
  commute_mapValue_iff_comp_pointConjugationAlgHom_eq.mp (hπ.commute _).symm

section Hom

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [_root_.HopfAlgebra R H]
  {B : Type w} [CommRing B] [_root_.Bialgebra R B]

/-- Conjugation by a rational point fixes the central homomorphisms `Spec B → Spec H`. -/
theorem IsCentralPoint.comp_pointConjugationBialgEquiv_eq_self {f : H →ₐc[R] B}
    (hf : IsCentralPoint (WithConv.toConv f.toAlgHom)) (g : WithConv (H →ₐ[R] R)) :
    f.comp (pointConjugationBialgEquiv g).toBialgHom = f :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [BialgHom.comp_toAlgHom, pointConjugationBialgEquiv_toAlgHom,
      hf.comp_pointConjugationAlgHom_eq_self]

/-- A conjugate of a homomorphism `Spec B → Spec H` by a rational point is central exactly when the
homomorphism is. -/
theorem isCentralPoint_comp_pointConjugationBialgEquiv_iff (f : H →ₐc[R] B)
    (g : WithConv (H →ₐ[R] R)) :
    IsCentralPoint (WithConv.toConv (f.comp (pointConjugationBialgEquiv g).toBialgHom).toAlgHom) ↔
      IsCentralPoint (WithConv.toConv f.toAlgHom) := by
  rw [← BialgHom.mapDomain_toConv_toAlgHom, isCentralPoint_mapDomain_bialgEquiv_iff]

end Hom

section FiniteType

open CategoryTheory

variable {R : Type u} [CommRing R]
variable {H : Type v} [CommRing H] [_root_.HopfAlgebra R H] [Algebra.FiniteType R H]

/-- Conjugation by a rational point as an automorphism of the coordinate Hopf algebra in the
category of finite-type commutative Hopf algebras.

This is the categorical packaging of `pointConjugationBialgEquiv`, used to transport
isomorphism-invariant properties of closed subgroup schemes along conjugation. -/
noncomputable def pointConjugationFiniteTypeIso (g : WithConv (H →ₐ[R] R)) :
    FiniteTypeCommHopfAlgCat.of R H ≅ FiniteTypeCommHopfAlgCat.of R H :=
  ObjectProperty.isoMk _ <|
    _root_.CommHopfAlgCat.isoMk (pointConjugationBialgEquiv g)

/-- The underlying bialgebra map of the finite-type point-conjugation isomorphism is the
point-conjugation bialgebra equivalence. -/
@[simp]
theorem pointConjugationFiniteTypeIso_hom (g : WithConv (H →ₐ[R] R)) :
    FiniteTypeCommHopfAlgCat.toBialgHom (pointConjugationFiniteTypeIso g).hom =
      (pointConjugationBialgEquiv g).toBialgHom := by
  simp only [pointConjugationFiniteTypeIso, ObjectProperty.isoMk_hom,
    _root_.CommHopfAlgCat.isoMk_hom, FiniteTypeCommHopfAlgCat.toBialgHom_ofHom]

end FiniteType

end TauCeti.HopfAlgebra

namespace BialgHom

open TauCeti WithConv

variable {R H K : Type*} [CommSemiring R] [CommSemiring H] [CommSemiring K]
  [HopfAlgebra R H] [HopfAlgebra R K]

/-- A morphism of affine groups intertwines conjugation by a point with conjugation by
its image. The equality is contravariant on coordinate algebras. -/
theorem comp_pointConjugationAlgHom_mapDomain (π : H →ₐc[R] K)
    (g : WithConv (K →ₐ[R] R)) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain π g)) =
      (HopfAlgebra.pointConjugationAlgHom g).comp π.toAlgHom := by
  apply WithConv.toConv_injective
  rw [HopfAlgebra.comp_pointConjugationAlgHom, ← BialgHom.mapDomain_apply,
    HopfAlgebra.toConv_pointConjugationAlgHom, map_mul, map_mul, map_inv]
  have hconst := DFunLike.congr_fun (BialgHom.mapValue_mapDomain π (Algebra.ofId R K)) g
  simp only [MonoidHom.comp_apply] at hconst
  rw [hconst]
  simp only [BialgHom.mapDomain_apply, AlgHom.id_comp]

variable [Coalgebra.IsCocomm R K]

/-- A point coming from a commutative affine group centralizes that group's image,
scheme-theoretically: conjugation restricts to the identity coordinate map. -/
theorem comp_pointConjugationAlgHom_mapDomain_of_isCocomm (π : H →ₐc[R] K)
    (t : WithConv (K →ₐ[R] R)) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (BialgHom.mapDomain π t)) =
      π.toAlgHom := by
  apply WithConv.toConv_injective
  rw [HopfAlgebra.comp_pointConjugationAlgHom]
  have ht : AlgHom.mapValue (H := H) (Algebra.ofId R K) (BialgHom.mapDomain π t) =
      BialgHom.mapDomain π (AlgHom.mapValue (H := K) (Algebra.ofId R K) t) := by
    exact (DFunLike.congr_fun (BialgHom.mapValue_mapDomain π (Algebra.ofId R K)) t).symm
  have hi : toConv π.toAlgHom = BialgHom.mapDomain π (toConv (AlgHom.id R K)) := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
  rw [ht, hi, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  simp [mul_comm]

end BialgHom

namespace LinearMap

open scoped TensorProduct

variable {R H M : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M]

/-- Applying a linear map to rational conjugation is specialization of the universal conjugation
morphism in the conjugating variable, followed by the linear map in the acted-on variable. -/
theorem apply_pointConjugationAlgHom (f : H →ₗ[R] M) (g : WithConv (H →ₐ[R] R)) (x : H) :
    f (TauCeti.HopfAlgebra.pointConjugationAlgHom g x) =
      TensorProduct.lid R M (TensorProduct.map g.ofConv.toLinearMap f
        (TauCeti.HopfAlgebra.conjugationAlgHom (R := R) (H := H) x)) := by
  rw [TauCeti.HopfAlgebra.pointConjugationAlgHom, AlgHom.comp_apply]
  induction TauCeti.HopfAlgebra.conjugationAlgHom (R := R) (H := H) x
      using TensorProduct.inductionOn with
  | add a b ha hb => simp_all
  | tmul a b => simp [AlgHom.mapValue_apply, ← Algebra.smul_def]

end LinearMap
