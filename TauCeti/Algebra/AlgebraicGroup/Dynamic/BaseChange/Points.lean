/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Action
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic

/-!
# Base change of dynamic subgroups on points

The tensor-product adjunction identifies points of a scalar-extended group with points
of the original group on the same value algebra. Under this identification the dynamic
parabolic, Levi, and unipotent subgroups of a cocharacter are unchanged. The extension
of a conjugation family and its value at the origin are unchanged as well.

All value algebras are allowed, including nonreduced ones. No flatness, smoothness,
finite-type, or field hypothesis is needed.

The constructions use `TauCeti.AlgHom.baseChangePointsMulEquiv` and the scalar extension
`BialgHom.baseChangeCocharacter` of a cocharacter. For a cocharacter `l` of the group over `K` and a
`K`-algebra `S`, the image of the point `l(u)` under `K → S` is the value of the scalar extension of
`l` to `S` (`BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom_tower`).

If the base change of a group over `R` is identified with a group over `S`, and a cocharacter over
`R` induces the cocharacter `l` over `S`, the dynamic subgroups of `l` are likewise those of the
cocharacter over `R` (`BialgEquiv.restrictPointsMulEquiv_mem_parabolic_iff` and its analogues).

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open TensorProduct WithConv TauCeti

namespace TauCeti.Cocharacter

variable {R S H A : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [Semiring H]
variable [CommSemiring A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

section Bialgebra

variable [Bialgebra R H]

/-- The map on multiplicative-group points is unchanged by scalar extension. -/
theorem baseChangePointsMulEquiv_pointsHom (l : H →ₐc[R] LaurentPolynomial R) (u : Aˣ) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (pointsHom A l u) =
      pointsHom A (l.baseChangeCocharacter S) u := by
  have hev : ((laurentEval (R := S) u).restrictScalars R).comp
      (_root_.AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S)) =
        laurentEval (R := R) u := by
    apply laurentEval_unique
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      LaurentPolynomial.mapAlgHom_T, laurentEval_T_one]
  apply WithConv.ofConv_injective
  apply Algebra.TensorProduct.ext'
  intro s h
  simp only [AlgHom.baseChangePointsMulEquiv_apply_ofConv, AlgHom.liftEquiv_tmul,
    pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, BialgHom.baseChangeCocharacter_tmul, map_smul]
  exact congrArg (s • ·) (AlgHom.congr_fun hev (l h)).symm

/-- **The values of a cocharacter under base change.** For a cocharacter `l` of `G_K`, where
`G = Spec H`, and a unit `u` of `K`, the image of `l(u)` in `G(S)` is the value of the base change
of `l` to `S` at the image of `u`. -/
theorem _root_.BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom_tower (S K : Type*)
    [CommSemiring S] [Algebra R S] [CommSemiring K] [Algebra R K] [Algebra K S]
    [IsScalarTower R K S]
    (l : K ⊗[R] H →ₐc[K] LaurentPolynomial K) (u : Kˣ) :
    AlgHom.mapValue (IsScalarTower.toAlgHom R K S)
        ((AlgHom.baseChangePointsMulEquiv (k := R)).symm (pointsHom K l u)) =
      (AlgHom.baseChangePointsMulEquiv (k := R)).symm (pointsHom S
        ((l.baseChangeCocharacter S).comp
          (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom)
        (Units.map (algebraMap K S) u)) := by
  ext h
  have key := LaurentPolynomial.hom_eval₂ (l (1 ⊗ₜ h)) (algebraMap K K) (algebraMap K S) u
  have hmap : AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K S) (l (1 ⊗ₜ h)) =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap K S) (l (1 ⊗ₜ h)) := by
    ext n
    simp [Algebra.ofId_apply]
  simpa [pointsHom_apply, BialgHom.mapDomain_apply, laurentEval_eq_eval₂, hmap,
    LaurentPolynomial.eval₂_mapRingHom] using key

/-- Base change carries the generic value of a cocharacter to the generic value of its
scalar extension. -/
theorem baseChangePointsMulEquiv_genericPoint (l : H →ₐc[R] LaurentPolynomial R) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (genericPoint A l) =
      genericPoint A (l.baseChangeCocharacter S) := by
  simp only [genericPoint_eq_pointsHom]
  exact baseChangePointsMulEquiv_pointsHom (S := S) l (LaurentPolynomial.genericUnit A)

/-- Constant Laurent-valued points commute with scalar extension. -/
theorem baseChangePointsMulEquiv_constPoint (g : WithConv (H →ₐ[R] A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (constPoint A g) =
      constPoint A (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g) := by
  rw [constPoint_apply, constPoint_apply]
  simpa only [AlgHom.mapValue_apply, IsScalarTower.restrictScalars_toAlgHom] using
    (AlgHom.mapValue_baseChangePointsMulEquiv
      (IsScalarTower.toAlgHom S A (LaurentPolynomial A)) g).symm

/-- Constant Laurent-valued points commute with restriction of points to the original coordinate
algebra. -/
theorem baseChangePointsMulEquiv_symm_constPoint (g : WithConv (S ⊗[R] H →ₐ[S] A)) :
    (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)).symm (constPoint A g) =
      constPoint A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)).symm g) := by
  rw [MulEquiv.symm_apply_eq, baseChangePointsMulEquiv_constPoint, MulEquiv.apply_symm_apply]

/-- Inclusion of polynomial-valued points commutes with scalar extension. -/
theorem baseChangePointsMulEquiv_ofPolyPoint (F : WithConv (H →ₐ[R] Polynomial A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (ofPolyPoint A F) =
      ofPolyPoint A (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) F) := by
  have hφ : (Polynomial.toLaurentAlg.restrictScalars S).restrictScalars R =
      (Polynomial.toLaurentAlg : Polynomial A →ₐ[A] LaurentPolynomial A).restrictScalars R :=
    AlgHom.ext fun _ ↦ rfl
  rw [ofPolyPoint_apply, ofPolyPoint_apply]
  simpa only [AlgHom.mapValue_apply, hφ] using
    (AlgHom.mapValue_baseChangePointsMulEquiv
      (Polynomial.toLaurentAlg.restrictScalars S) F).symm

/-- Evaluation at the origin commutes with scalar extension. -/
theorem baseChangePointsMulEquiv_evalZeroPoint (F : WithConv (H →ₐ[R] Polynomial A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (evalZeroPoint A F) =
      evalZeroPoint A (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) F) := by
  have hφ : ((Polynomial.aeval (R := A) (0 : A)).restrictScalars S).restrictScalars R =
      (Polynomial.aeval (R := A) (0 : A)).restrictScalars R := AlgHom.ext fun _ ↦ rfl
  rw [evalZeroPoint_apply, evalZeroPoint_apply]
  simpa only [AlgHom.mapValue_apply, hφ] using
    (AlgHom.mapValue_baseChangePointsMulEquiv
      ((Polynomial.aeval (R := A) (0 : A)).restrictScalars S) F).symm

end Bialgebra

variable [HopfAlgebra R H]

/-- Conjugation families commute with scalar extension. -/
theorem baseChangePointsMulEquiv_conjugate (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (conjugate A l g) =
      conjugate A (l.baseChangeCocharacter S)
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g) := by
  simp only [conjugate_apply, map_mul, map_inv, baseChangePointsMulEquiv_genericPoint,
    baseChangePointsMulEquiv_constPoint]

/-- A point belongs to the dynamic parabolic exactly when its scalar extension does. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_parabolic_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g ∈
        parabolic A (l.baseChangeCocharacter S) ↔
      g ∈ parabolic A l := by
  simp only [mem_parabolic_iff]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨(AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)).symm F, ?_⟩
    apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)
      (R := LaurentPolynomial A)).injective
    rw [baseChangePointsMulEquiv_ofPolyPoint, MulEquiv.apply_symm_apply,
      baseChangePointsMulEquiv_conjugate, hF]
  · rintro ⟨F, hF⟩
    refine ⟨AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) F, ?_⟩
    rw [← baseChangePointsMulEquiv_ofPolyPoint, hF, baseChangePointsMulEquiv_conjugate]

/-- Polynomial extension of a conjugation family commutes with scalar extension. -/
theorem baseChangePointsMulEquiv_extend (l : H →ₐc[R] LaurentPolynomial R)
    (g : parabolic A l) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (extend A l g) =
      extend A (l.baseChangeCocharacter S)
        ⟨AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g.val,
          (baseChangePointsMulEquiv_mem_parabolic_iff l g.val).mpr g.property⟩ := by
  apply (extend_unique ?_).symm
  rw [← baseChangePointsMulEquiv_ofPolyPoint, ofPolyPoint_extend,
    baseChangePointsMulEquiv_conjugate]

/-- Taking the dynamic limit commutes with scalar extension. -/
theorem baseChangePointsMulEquiv_limit (l : H →ₐc[R] LaurentPolynomial R)
    (g : parabolic A l) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (limit A l g) =
      limit A (l.baseChangeCocharacter S)
        ⟨AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g.val,
          (baseChangePointsMulEquiv_mem_parabolic_iff l g.val).mpr g.property⟩ := by
  rw [limit_apply, limit_apply, baseChangePointsMulEquiv_evalZeroPoint,
    baseChangePointsMulEquiv_extend]

/-- A point belongs to the dynamic Levi exactly when its scalar extension does. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_levi_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g ∈
        levi A (l.baseChangeCocharacter S) ↔
      g ∈ levi A l := by
  rw [mem_levi_iff, mem_levi_iff, ← baseChangePointsMulEquiv_conjugate,
    ← baseChangePointsMulEquiv_constPoint]
  exact (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)
    (R := LaurentPolynomial A)).injective.eq_iff

/-- A point belongs to the dynamic unipotent subgroup exactly when its scalar extension does. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_unipotent_iff (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) g ∈
        unipotent A (l.baseChangeCocharacter S) ↔
      g ∈ unipotent A l := by
  rw [mem_unipotent_iff, mem_unipotent_iff]
  constructor
  · rintro ⟨hg, hlim⟩
    have hg' := (baseChangePointsMulEquiv_mem_parabolic_iff l g).mp hg
    refine ⟨hg', (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H)).injective ?_⟩
    rw [baseChangePointsMulEquiv_limit, hlim, map_one]
  · rintro ⟨hg, hlim⟩
    refine ⟨(baseChangePointsMulEquiv_mem_parabolic_iff l g).mpr hg, ?_⟩
    rw [← baseChangePointsMulEquiv_limit l ⟨g, hg⟩, hlim, map_one]

end TauCeti.Cocharacter

namespace BialgEquiv

open TauCeti.Cocharacter

/-- The restriction of a point `g` along a generic fibre `e`, extended by scalar linearity, is `g`
composed with `e`. -/
theorem baseChangePointsMulEquiv_restrictPointsMulEquiv {R S H H' A : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] [Semiring H] [Bialgebra R H] [Semiring H'] [Bialgebra S H']
    [CommSemiring A] [Algebra S A] [Algebra R A] [IsScalarTower R S A] (e : S ⊗[R] H ≃ₐc[S] H')
    (g : WithConv (H' →ₐ[S] A)) :
    TauCeti.AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (e.restrictPointsMulEquiv A g) =
      BialgHom.mapDomain e.toBialgHom g := by
  apply WithConv.ofConv_injective
  ext h
  simp

variable {R S H H' A : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H]
  [HopfAlgebra R H] [CommRing H'] [HopfAlgebra S H'] [CommRing A] [Algebra S A] [Algebra R A]
  [IsScalarTower R S A] (e : S ⊗[R] H ≃ₐc[S] H') {l : H' →ₐc[S] LaurentPolynomial S}
  {m : H →ₐc[R] LaurentPolynomial R}

/-- If `m` is a cocharacter of a model whose base change corresponds to `l` under the identification
`e` of the generic fibre, then a point lies in the dynamic parabolic subgroup of `l` exactly when
its restriction to the model lies in that of `m`. -/
theorem restrictPointsMulEquiv_mem_parabolic_iff
    (hm : m.baseChangeCocharacter S = l.comp e.toBialgHom) {g : WithConv (H' →ₐ[S] A)} :
    e.restrictPointsMulEquiv A g ∈ parabolic A m ↔ g ∈ parabolic A l := by
  rw [← baseChangePointsMulEquiv_mem_parabolic_iff (S := S),
    baseChangePointsMulEquiv_restrictPointsMulEquiv, hm,
    ← e.toBialgHom.mem_parabolic_iff_of_surjective e.surjective]

/-- If `m` is a cocharacter of a model whose base change corresponds to `l` under the identification
`e` of the generic fibre, then a point lies in the dynamic unipotent subgroup of `l` exactly when
its restriction to the model lies in that of `m`. -/
theorem restrictPointsMulEquiv_mem_unipotent_iff
    (hm : m.baseChangeCocharacter S = l.comp e.toBialgHom) {g : WithConv (H' →ₐ[S] A)} :
    e.restrictPointsMulEquiv A g ∈ unipotent A m ↔ g ∈ unipotent A l := by
  rw [← baseChangePointsMulEquiv_mem_unipotent_iff (S := S),
    baseChangePointsMulEquiv_restrictPointsMulEquiv, hm,
    ← e.toBialgHom.mem_unipotent_iff_of_surjective e.surjective]

/-- If `m` is a cocharacter of a model whose base change corresponds to `l` under the identification
`e` of the generic fibre, then a point lies in the dynamic Levi subgroup of `l` exactly when
its restriction to the model lies in that of `m`. -/
theorem restrictPointsMulEquiv_mem_levi_iff
    (hm : m.baseChangeCocharacter S = l.comp e.toBialgHom) {g : WithConv (H' →ₐ[S] A)} :
    e.restrictPointsMulEquiv A g ∈ levi A m ↔ g ∈ levi A l := by
  rw [← baseChangePointsMulEquiv_mem_levi_iff (S := S),
    baseChangePointsMulEquiv_restrictPointsMulEquiv, hm,
    ← mem_levi_iff_of_surjective e.toBialgHom e.surjective]

end BialgEquiv
