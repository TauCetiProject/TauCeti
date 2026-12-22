/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.LinearAlgebra.Matrix.LeftMulMatrix
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# The transfer on `K₁` along a finite projective ring homomorphism

Let `f : R →+* S` be a homomorphism of possibly noncommutative rings making `S` a finitely
generated projective right `R`-module, that is, `Sᵐᵒᵖ` a finitely generated projective
`Rᵐᵒᵖ`-module through `fᵐᵒᵖ`. Restriction of scalars then sends finitely generated projective right
`S`-modules to finitely generated projective right `R`-modules, and an automorphism of an
`S`-module to the same map viewed as an automorphism of the underlying `R`-module. Through
Bass's presentation of `K₁` by automorphism classes (`TauCeti.FiniteProjectiveRight.bassK1Equiv`)
this gives the **transfer**

```text
f_* : K₁(S) →* K₁(R),   [P, α] ↦ [P viewed as an R-module, α].
```

It is the degree-one companion of the transfer `RingHom.finiteProjectiveModulesK0Restrict` on
projective `K₀`.

When `R` is commutative and `S` is an `R`-algebra with a basis `b` indexed by `κ`, the transfer
sends the class of an invertible matrix `u` over `S` to the class of its *restriction matrix*, the
`(ι × κ)`-square matrix over `R` whose `(i, j)` block is the matrix in `b` of left multiplication by
`u i j`. When moreover `S` is commutative and free of finite rank, Silvester's determinant of block
matrices (`Matrix.det_det`) identifies the determinant of the transfer with the algebra norm of the
determinant: on determinants, the transfer is the norm, `det (f_* x) = N_{S/R} (det x)`, and the
transfer after extension of scalars raises the determinant to the power of the degree. When
`SK₁(R)` is trivial, for instance over a field, `det` is injective on `K₁(R)`, and for any free
`R`-algebra `S` of finite rank the transfer of the class of a unit `z` is the class of its norm
`N_{S/R} z`; for a finite field extension this is the field norm.

## Main definitions

* `RingHom.algebraicK1Transfer f hfin hproj`: the transfer `K₁(S) →* K₁(R)`.

## Main results

* `RingHom.algebraicK1Transfer_toMul_bassK1Equiv_of`: the transfer of the class of an automorphism
  is the class of the same automorphism with scalars restricted.
* `RingHom.algebraicK1Transfer_id`, `RingHom.algebraicK1Transfer_comp`: the transfer is
  contravariantly functorial, with primed forms for ring homomorphisms only propositionally equal
  to the identity or to a composite.
* `RingHom.algebraicK1Transfer_mkOfFintype_of_basis`: for an algebra with a basis, the transfer of
  the class of `u` is the class of its restriction matrix.
* `RingHom.det_algebraicK1Transfer`: for a free commutative algebra of finite rank,
  `det (f_* x) = N_{S/R} (det x)`.
* `RingHom.det_algebraicK1Transfer_map`: in that case `det (f_* (f^* x)) = (det x) ^ [S : R]`.
* `RingHom.algebraicK1Transfer_ofUnits_of_specialAlgebraicK1_eq_bot`: for a free algebra of finite
  rank over a commutative ring `R` with trivial `SK₁(R)`, the transfer of the class of a unit `z` is
  the class of `N_{S/R} z`; `RingHom.algebraicK1Transfer_ofUnits_of_field` is the case of a field.

The finiteness and projectivity hypotheses along `algebraMap R S` follow from the usual ones on `S`
as an `R`-module by `TauCeti.finite_op_algebraMap_iff` and `TauCeti.projective_op_algebraMap_iff`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, §1,
  Lemma 1.7 and Corollary 1.7.1, for the transfer on `K₁` and its determinant.
* J. R. Silvester, *Determinants of block matrices*, The Mathematical Gazette 84 (2000), for the
  determinant of the restriction matrix.
-/

public noncomputable section

open CategoryTheory Matrix TauCeti

universe u

namespace RingHom

section Ring

variable {R S T : Type u} [Ring R] [Ring S] [Ring T] (f : R →+* S)
  (hfin : letI := (RingHom.op f).toModule; Module.Finite Rᵐᵒᵖ Sᵐᵒᵖ)
  (hproj : letI := (RingHom.op f).toModule; Module.Projective Rᵐᵒᵖ Sᵐᵒᵖ)

/-- **The transfer on `K₁`.** A ring homomorphism `f : R →+* S` making `S` a finitely generated
projective right `R`-module induces `K₁(S) →* K₁(R)`, sending the class of an automorphism of a
finitely generated projective right `S`-module to the class of the same automorphism with scalars
restricted along `f`. -/
def algebraicK1Transfer : AlgebraicK1 S →* AlgebraicK1 R :=
  MonoidHom.toAdditive.symm <|
    (FiniteProjectiveRight.bassK1Equiv R).toAddMonoidHom.comp <|
      (BassK1.map ((RingHom.op f).finiteProjectiveModulesRestrictScalars hfin hproj)).comp
        (FiniteProjectiveRight.bassK1Equiv S).symm.toAddMonoidHom

/-- Under the identifications of Bass's `K₁` with algebraic `K₁`, restriction of scalars on
automorphism classes is the transfer. -/
theorem bassK1Equiv_bassK1Map_restrictScalars (x : BassK1 (FiniteProjectiveRight S)) :
    FiniteProjectiveRight.bassK1Equiv R
        (BassK1.map ((RingHom.op f).finiteProjectiveModulesRestrictScalars hfin hproj) x) =
      .ofMul (f.algebraicK1Transfer hfin hproj (FiniteProjectiveRight.bassK1Equiv S x).toMul) := by
  simp [algebraicK1Transfer]

/-- The transfer sends the class of an automorphism `a` to the class of `a` with scalars
restricted. -/
@[simp]
theorem algebraicK1Transfer_toMul_bassK1Equiv_of {X : FiniteProjectiveRight S} (a : X ≅ X) :
    f.algebraicK1Transfer hfin hproj (FiniteProjectiveRight.bassK1Equiv S (BassK1.of a)).toMul =
      (FiniteProjectiveRight.bassK1Equiv R (BassK1.of
        (((RingHom.op f).finiteProjectiveModulesRestrictScalars hfin hproj).mapIso a))).toMul := by
  rw [← BassK1.map_of, bassK1Equiv_bassK1Map_restrictScalars, toMul_ofMul]

/-- Two functors that agree after the inclusion into all modules induce the same map on Bass's
`K₁`. -/
private theorem bassK1Map_eq_of_compι {F G : FiniteProjectiveRight S ⥤ FiniteProjectiveRight R}
    [F.Additive] [G.Additive]
    (e : F ⋙ (finiteProjectiveModules Rᵐᵒᵖ).ι ≅ G ⋙ (finiteProjectiveModules Rᵐᵒᵖ).ι) :
    BassK1.map F = BassK1.map G :=
  BassK1.map_congr F (Functor.fullyFaithfulCancelRight _ e)

/-- The transfer along a ring endomorphism equal to the identity is the identity. -/
theorem algebraicK1Transfer_id' (f : R →+* R) (h : f = RingHom.id R)
    (hfin : letI := (RingHom.op f).toModule; Module.Finite Rᵐᵒᵖ Rᵐᵒᵖ)
    (hproj : letI := (RingHom.op f).toModule; Module.Projective Rᵐᵒᵖ Rᵐᵒᵖ) :
    f.algebraicK1Transfer hfin hproj = MonoidHom.id _ := by
  have hop : RingHom.op f = RingHom.id Rᵐᵒᵖ := by subst h; rfl
  have hmap : BassK1.map ((RingHom.op f).finiteProjectiveModulesRestrictScalars hfin hproj) =
      AddMonoidHom.id _ := by
    rw [← BassK1.map_id]
    exact bassK1Map_eq_of_compι
      ((RingHom.op f).finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj ≪≫
        Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsId' _ hop) ≪≫
        Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)
  ext x
  simp [algebraicK1Transfer, hmap]

/-- The transfer along the identity is the identity. -/
@[simp]
theorem algebraicK1Transfer_id
    (hfin : letI := (RingHom.op (RingHom.id R)).toModule; Module.Finite Rᵐᵒᵖ Rᵐᵒᵖ)
    (hproj : letI := (RingHom.op (RingHom.id R)).toModule; Module.Projective Rᵐᵒᵖ Rᵐᵒᵖ) :
    (RingHom.id R).algebraicK1Transfer hfin hproj = MonoidHom.id _ :=
  algebraicK1Transfer_id' _ rfl hfin hproj

/-- **Transfer in a tower.** The transfer along a ring homomorphism equal to a composite `g ∘ f`
is the composite of the transfers along `g` and along `f`, in the reverse order. -/
theorem algebraicK1Transfer_comp' (g : S →+* T) (gf : R →+* T) (h : gf = g.comp f)
    (hgfin : letI := (RingHom.op g).toModule; Module.Finite Sᵐᵒᵖ Tᵐᵒᵖ)
    (hgproj : letI := (RingHom.op g).toModule; Module.Projective Sᵐᵒᵖ Tᵐᵒᵖ)
    (hgffin : letI := (RingHom.op gf).toModule; Module.Finite Rᵐᵒᵖ Tᵐᵒᵖ)
    (hgfproj : letI := (RingHom.op gf).toModule; Module.Projective Rᵐᵒᵖ Tᵐᵒᵖ) :
    gf.algebraicK1Transfer hgffin hgfproj =
      (f.algebraicK1Transfer hfin hproj).comp (g.algebraicK1Transfer hgfin hgproj) := by
  have hop : RingHom.op gf = (RingHom.op g).comp (RingHom.op f) := by subst h; rfl
  have hmap : BassK1.map ((RingHom.op gf).finiteProjectiveModulesRestrictScalars hgffin hgfproj) =
      (BassK1.map ((RingHom.op f).finiteProjectiveModulesRestrictScalars hfin hproj)).comp
        (BassK1.map ((RingHom.op g).finiteProjectiveModulesRestrictScalars hgfin hgproj)) := by
    rw [← BassK1.map_comp]
    exact bassK1Map_eq_of_compι
      ((RingHom.op gf).finiteProjectiveModulesRestrictScalarsCompιIso hgffin hgfproj ≪≫
        Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsComp' _ _ _ hop) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          ((RingHom.op g).finiteProjectiveModulesRestrictScalarsCompιIso hgfin hgproj).symm _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _
          ((RingHom.op f).finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).symm ≪≫
        (Functor.associator _ _ _).symm)
  ext x
  simp [algebraicK1Transfer, hmap]

/-- **Transfer in a tower.** The transfer along a composite `g ∘ f` is the composite of the
transfers along `g` and along `f`, in the reverse order. -/
@[simp]
theorem algebraicK1Transfer_comp (g : S →+* T)
    (hgfin : letI := (RingHom.op g).toModule; Module.Finite Sᵐᵒᵖ Tᵐᵒᵖ)
    (hgproj : letI := (RingHom.op g).toModule; Module.Projective Sᵐᵒᵖ Tᵐᵒᵖ)
    (hgffin : letI := (RingHom.op (g.comp f)).toModule; Module.Finite Rᵐᵒᵖ Tᵐᵒᵖ)
    (hgfproj : letI := (RingHom.op (g.comp f)).toModule; Module.Projective Rᵐᵒᵖ Tᵐᵒᵖ) :
    (g.comp f).algebraicK1Transfer hgffin hgfproj =
      (f.algebraicK1Transfer hfin hproj).comp (g.algebraicK1Transfer hgfin hgproj) :=
  f.algebraicK1Transfer_comp' hfin hproj g _ rfl hgfin hgproj hgffin hgfproj

end Ring

section Algebra

variable {R S : Type u} [CommRing R] [Ring S] [Algebra R S]

variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ R S)
  {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- On `S^ι` with scalars restricted to `R`, `c : Rᵐᵒᵖ` acts by right multiplication by `c` in
each coordinate. -/
private theorem restrictScalars_free_smul_apply [_root_.Finite ι] (c : Rᵐᵒᵖ)
    (v : (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj
      (FiniteProjectiveRight.free S ι).obj) (i : ι) :
    (c • v) i = v i * algebraMap R S c.unop :=
  (rfl)

/-- The coordinates in `b` identify `S^ι`, with scalars restricted to `R`, with `R^(ι × κ)`. -/
private def restrictScalarsFreeLinearEquiv :
    (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj
      (FiniteProjectiveRight.free S ι).obj ≃ₗ[Rᵐᵒᵖ] (ι × κ → R) where
  toFun v p := b.repr (v p.1) p.2
  invFun c i := b.equivFun.symm fun k ↦ c (i, k)
  -- Addition on `S^ι` with scalars restricted is, by definition, coordinatewise.
  map_add' v w := funext fun p ↦ by
    simp [show (v + w) p.1 = v p.1 + w p.1 from rfl]
  map_smul' c v := funext fun p ↦ by
    rw [restrictScalars_free_smul_apply, ← Algebra.commutes, ← Algebra.smul_def]
    simp [mul_comm]
  left_inv v := funext fun i ↦ by simp
  right_inv c := funext fun p ↦ by simp [Finsupp.single_apply]

omit [DecidableEq ι] in
/-- `restrictScalarsFreeLinearEquiv b` sends a column over `S` to its coordinates in `b`. -/
private theorem restrictScalarsFreeLinearEquiv_apply
    (v : (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj
      (ModuleCat.of Sᵐᵒᵖ (ι → S))) :
    restrictScalarsFreeLinearEquiv b v = fun p ↦ b.repr (v p.1) p.2 :=
  rfl

variable (hfin : letI := (RingHom.op (algebraMap R S)).toModule; Module.Finite Rᵐᵒᵖ Sᵐᵒᵖ)
  (hproj : letI := (RingHom.op (algebraMap R S)).toModule; Module.Projective Rᵐᵒᵖ Sᵐᵒᵖ)

/-- **The transfer of a matrix class along an algebra with a basis.** If `S` is an algebra over a
commutative ring `R` with a basis `b` indexed by `κ`, the transfer sends the class of an invertible
matrix `u` over `S` to the class of its restriction matrix `v`, whose `(i, j)` block is the matrix
in `b` of left multiplication by `u i j`. -/
theorem algebraicK1Transfer_mkOfFintype_of_basis (u : GL ι S) (v : GL (ι × κ) R)
    (hv : (v : Matrix (ι × κ) (ι × κ) R) =
      Matrix.comp ι ι κ κ R ((u : Matrix ι ι S).map (Algebra.leftMulMatrix b))) :
    (algebraMap R S).algebraicK1Transfer hfin hproj (AlgebraicK1.mkOfFintype S ι u) =
      AlgebraicK1.mkOfFintype R (ι × κ) v := by
  let e : ((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalars hfin hproj).obj
      (FiniteProjectiveRight.free S ι) ≅ FiniteProjectiveRight.free R (ι × κ) :=
    ObjectProperty.isoMk _
      (((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalarsCompιIso
        hfin hproj).app _ ≪≫ (restrictScalarsFreeLinearEquiv b).toModuleIso)
  rw [← toMul_ofMul (AlgebraicK1.mkOfFintype S ι u),
    ← FiniteProjectiveRight.bassK1Equiv_of_autFreeEquiv, algebraicK1Transfer_toMul_bassK1Equiv_of,
    BassK1.of_congr e (b := (FiniteProjectiveRight.autFreeEquiv R _ v).asIso) ?_,
    FiniteProjectiveRight.bassK1Equiv_of_autFreeEquiv, toMul_ofMul]
  -- `e` is the identification of the underlying modules followed by the coordinates in `b`.
  have he : e.hom.hom =
      ((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalarsCompιIso
        hfin hproj).hom.app _ ≫ (restrictScalarsFreeLinearEquiv b).toModuleIso.hom :=
    rfl
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom,
    finiteProjectiveModulesRestrictScalars_map_hom, he,
    finiteProjectiveModulesRestrictScalarsCompιIso_hom_app, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, cancel_epi]
  ext w p
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.restrictScalars.map_apply,
    FiniteProjectiveRight.autFreeEquiv_asIso_hom_hom_hom, mulVecBilin_apply, hv,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  -- Read both sides in coordinates with `restrictScalarsFreeLinearEquiv_apply`; the left side is
  -- then the coordinates of `u *ᵥ w` (`mulVecBilin_apply`). `rw` cannot perform these rewrites,
  -- since `w` is typed by the carrier of restriction of scalars rather than by `ι → S`.
  exact (congrFun (restrictScalarsFreeLinearEquiv_apply b _) p).trans
    ((congrFun (Algebra.comp_map_leftMulMatrix_mulVec_repr b (u : Matrix ι ι S) w) p).symm.trans
      (congrArg (fun c ↦ (_ *ᵥ c) p) (restrictScalarsFreeLinearEquiv_apply b w).symm))

/-- **The transfer on units when `SK₁(R)` is trivial.** For a free `R`-algebra `S` of finite rank
over a commutative ring with trivial special `K₁`, the transfer of the class of a unit `z` is the
class of its norm `N_{S/R} z`. -/
theorem algebraicK1Transfer_ofUnits_of_specialAlgebraicK1_eq_bot [Module.Free R S]
    (h : specialAlgebraicK1 R = ⊥) (z : Sˣ) :
    (algebraMap R S).algebraicK1Transfer hfin hproj (AlgebraicK1.ofUnits S z) =
      AlgebraicK1.ofUnits R (Units.map (Algebra.norm R : S →* R) z) := by
  have : Module.Finite R S := finite_op_algebraMap_iff.1 hfin
  let b := (Module.Free.chooseBasis R S).reindex (Fintype.equivFin _)
  -- `[z]` is the class of the `1 × 1` matrix `(z)`, whose restriction matrix is the matrix of
  -- left multiplication by `z` in `b`, reindexed along `Fin 1 × κ ≃ κ`.
  let v : GL (Fin 1 × Fin (Fintype.card (Module.Free.ChooseBasisIndex R S))) R :=
    Units.map ((Matrix.compRingEquiv _ _ R).toRingHom.comp
      (Algebra.leftMulMatrix b).toRingHom.mapMatrix : _ →+* _).toMonoidHom
      (Matrix.GeneralLinearGroup.scalar (Fin 1) z)
  have hv : (v : Matrix _ _ R) = (Algebra.leftMulMatrix b (z : S)).submatrix
      (Equiv.uniqueProd _ (Fin 1)) (Equiv.uniqueProd _ (Fin 1)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [v, Subsingleton.elim i j]
  rw [AlgebraicK1.ofUnits_apply, ← AlgebraicK1.mkOfFintype_fin,
    algebraicK1Transfer_mkOfFintype_of_basis b hfin hproj _ v rfl]
  apply AlgebraicK1.det_injective_of_specialAlgebraicK1_eq_bot h
  ext
  simp only [AlgebraicK1.det_mkOfFintype, AlgebraicK1.det_ofUnits,
    Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map,
    Algebra.norm_eq_matrix_det b]
  rw [hv, Matrix.det_submatrix_equiv_self]

end Algebra

section CommRing

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S]
  (hfin : letI := (RingHom.op (algebraMap R S)).toModule; Module.Finite Rᵐᵒᵖ Sᵐᵒᵖ)
  (hproj : letI := (RingHom.op (algebraMap R S)).toModule; Module.Projective Rᵐᵒᵖ Sᵐᵒᵖ)

/-- **The determinant of the transfer is the norm of the determinant.** For a commutative
`R`-algebra `S` that is free of finite rank, `det (f_* x) = N_{S/R} (det x)`. Freeness is needed:
Mathlib's `Algebra.norm` takes the value `1` on algebras without a finite basis. -/
@[simp]
theorem det_algebraicK1Transfer (x : AlgebraicK1 S) :
    AlgebraicK1.det R ((algebraMap R S).algebraicK1Transfer hfin hproj x) =
      Units.map (Algebra.norm R : S →* R) (AlgebraicK1.det S x) := by
  have : Module.Finite R S := finite_op_algebraMap_iff.1 hfin
  obtain ⟨n, u, rfl⟩ := AlgebraicK1.exists_mk x
  let b := (Module.Free.chooseBasis R S).reindex (Fintype.equivFin _)
  let v : GL (Fin n × Fin (Fintype.card (Module.Free.ChooseBasisIndex R S))) R :=
    Units.map ((Matrix.compRingEquiv _ _ R).toRingHom.comp
      (Algebra.leftMulMatrix b).toRingHom.mapMatrix : _ →+* _).toMonoidHom u
  rw [← AlgebraicK1.mkOfFintype_fin, algebraicK1Transfer_mkOfFintype_of_basis b hfin hproj u v rfl]
  ext
  simpa [v, Algebra.norm_eq_matrix_det b] using
    (Matrix.det_det (u : Matrix (Fin n) (Fin n) S) (Algebra.leftMulMatrix b).toRingHom).symm

/-- **Transfer after extension of scalars on determinants.** For a free `R`-algebra `S` of rank
`d`, the determinant of the transfer of the image of `x ∈ K₁(R)` is `det(x)ᵈ`. -/
theorem det_algebraicK1Transfer_map (x : AlgebraicK1 R) :
    AlgebraicK1.det R
        ((algebraMap R S).algebraicK1Transfer hfin hproj (AlgebraicK1.map (algebraMap R S) x)) =
      AlgebraicK1.det R x ^ Module.finrank R S := by
  ext
  simp [det_algebraicK1Transfer, Algebra.norm_algebraMap]

end CommRing

section Field

variable {K L : Type u} [Field K] [Ring L] [Algebra K L]
  (hfin : letI := (RingHom.op (algebraMap K L)).toModule; Module.Finite Kᵐᵒᵖ Lᵐᵒᵖ)
  (hproj : letI := (RingHom.op (algebraMap K L)).toModule; Module.Projective Kᵐᵒᵖ Lᵐᵒᵖ)

/-- **The transfer on units over a field is the norm.** For an algebra `L` of finite dimension over
a field `K`, the transfer of the class of a unit `z` is the class of its norm
`N_{L/K} z`; for a finite field extension this is the field norm. -/
theorem algebraicK1Transfer_ofUnits_of_field (z : Lˣ) :
    (algebraMap K L).algebraicK1Transfer hfin hproj (AlgebraicK1.ofUnits L z) =
      AlgebraicK1.ofUnits K (Units.map (Algebra.norm K : L →* K) z) :=
  algebraicK1Transfer_ofUnits_of_specialAlgebraicK1_eq_bot hfin hproj
    (specialAlgebraicK1_eq_bot_of_euclideanDomain K) z

end Field

end RingHom
