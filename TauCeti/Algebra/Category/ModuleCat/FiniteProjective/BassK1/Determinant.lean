/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1.Action
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.StalkRank
public import TauCeti.RingTheory.Norm.Projective
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Units
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Semilocal
import TauCeti.LinearAlgebra.Determinant.Projective.Operations

/-!
# Determinants of classes in `K₁` of a commutative ring

For a commutative ring `R`, the determinant `det : K₁(R) →* Rˣ` is defined by invertible matrices.
This file computes it on the classes which are given by projective modules rather than by matrices.

* The class `[X, a]` of an automorphism `a` of a finitely generated projective module `X` has
  determinant `det a`, the determinant `LinearMap.projectiveDet` of an endomorphism of a projective
  module. The module `X` need not be free, and then the determinant `LinearMap.det`, which is `1`
  for a module without a finite basis, gives the wrong answer.
* A class `r ∈ K₀(A)` acts on `K₁(B)`, for a commutative `A`-algebra `B`, by
  `[P] • [X, a] = [X ⊗[A] P, a ⊗ 1]`. On determinants this is raising to the power of the rank,
  `det (r • x) = (det x) ^ rank r`. The rank is a locally constant function on `Spec A`, pulled back
  to `Spec B`, and the power is the locally constant power of a unit
  (`Units.instModuleLocallyConstantAdditive`).
* For a commutative `R`-algebra `S` which is finitely generated and projective as an `R`-module, the
  transfer `f_* : K₁(S) → K₁(R)` is the norm on determinants, `det (f_* x) = N_{S/R} (det x)`, where
  `N_{S/R}` is the norm `Algebra.projectiveNorm` of a finite projective algebra. After extension of
  scalars, `det (f_* (f^* x)) = (det x) ^ [S : R]`, where the degree `[S : R]` is again a locally
  constant function.

## Main results

* `TauCeti.FiniteProjectiveRight.val_det_toMul_bassK1Equiv_of`: `det [X, a] = det a`.
* `TauCeti.AlgebraicK1.toAdditive_det_smul`: `det (r • x) = (det x) ^ rank r`;
  `TauCeti.AlgebraicK1.toAdditive_det_splitK0_of_smul` is the case of a module of constant rank.
* `TauCeti.AlgebraicK1.smul_mem_specialAlgebraicK1`: the action of `K₀(A)` preserves `SK₁(B)`.
* `RingHom.det_algebraicK1Transfer`: `det (f_* x) = N_{S/R} (det x)`;
  `RingHom.det_algebraicK1Transfer_of_free` is the case of a free algebra and of Mathlib's
  `Algebra.norm`.
* `RingHom.toAdditive_det_algebraicK1Transfer_map`: `det (f_* (f^* x)) = (det x) ^ [S : R]`;
  `RingHom.det_algebraicK1Transfer_map_of_free` is the case of a free algebra.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, §1,
  Lemma 1.6 and 1.6.1 for the classes of automorphisms and the action of `K₀`, and Lemma 1.7 and
  Corollary 1.7.1 for the transfer.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix TauCeti

universe u

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.FiniteProjectiveRight

variable {R : Type u} [CommRing R]

/-- The determinant of the action of a square matrix on columns, as a map of right modules. -/
private theorem projectiveDet_mulVecBilin {ι : Type} [Fintype ι] [DecidableEq ι]
    [Module.Finite Rᵐᵒᵖ (ι → R)] [Module.Projective Rᵐᵒᵖ (ι → R)] (u : Matrix ι ι R) :
    LinearMap.projectiveDet (mulVecBilin R Rᵐᵒᵖ u) = .op u.det := by
  -- the identity of `ι → R`, from left modules to right modules
  let e : (ι → R) ≃ₛₗ[(RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)] (ι → R) :=
    { AddEquiv.refl (ι → R) with map_smul' := fun r v ↦ funext fun i ↦ mul_comm r (v i) }
  have h := LinearMap.projectiveDet_eq_of_semilinearEquiv e (Matrix.toLin' u)
    (mulVecBilin R Rᵐᵒᵖ u) fun _ ↦ rfl
  simpa using h

/-- **The determinant of the class of an automorphism.** For an automorphism `a` of a finitely
generated projective right module `X` over a commutative ring `R`, the class `[X, a]` in `K₁(R)` has
determinant `det a`. As right modules over `R` are modules over `Rᵐᵒᵖ`, the determinant of `a` is an
element of `Rᵐᵒᵖ`. -/
theorem val_det_toMul_bassK1Equiv_of {X : FiniteProjectiveRight R} (a : X ≅ X) :
    (AlgebraicK1.det R (bassK1Equiv R (BassK1.of a)).toMul : R) =
      (LinearMap.projectiveDet a.hom.hom.hom).unop := by
  -- For `t : X ⊞ Y ≅ Rⁿ`, both sides are the determinant of `t⁻¹ (a ⊕ 1) t`.
  obtain ⟨Y, n, ⟨t⟩⟩ := exists_biprod_iso_free X
  have : Module.Free Rᵐᵒᵖ R := .of_equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  have : Module.Finite Rᵐᵒᵖ R := .equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  let c := t.symm ≪≫ biprod.mapIso a (Iso.refl Y) ≪≫ t
  let π : (Fin n → R) →ₗ[Rᵐᵒᵖ] X.obj := (t.inv ≫ biprod.fst).hom.hom
  let σ : X.obj →ₗ[Rᵐᵒᵖ] (Fin n → R) := (biprod.inl ≫ t.hom).hom.hom
  have hπσ : π ∘ₗ σ = LinearMap.id := by
    have h : (biprod.inl ≫ t.hom) ≫ t.inv ≫ biprod.fst = 𝟙 X := by simp
    exact congr(($h).hom.hom)
  have hc : c.hom = (t.inv ≫ biprod.fst) ≫ a.hom ≫ biprod.inl ≫ t.hom +
      (𝟙 _ - (t.inv ≫ biprod.fst) ≫ biprod.inl ≫ t.hom) := by
    have h : biprod.map a.hom (𝟙 Y) = biprod.fst ≫ a.hom ≫ biprod.inl +
        (𝟙 _ - biprod.fst ≫ biprod.inl) := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
    simp [c, h]
  have hu := autFreeEquiv_asIso_hom_hom_hom ((autFreeEquiv R (Fin n)).symm (.of c))
  rw [MulEquiv.apply_symm_apply] at hu
  rw [bassK1Equiv_of t, toMul_ofMul, AlgebraicK1.det_mkOfFintype, GeneralLinearGroup.val_det_apply,
    LinearMap.projectiveDet_eq_det_of_comp_eq_id π σ hπσ, ← MulOpposite.unop_op (det _),
    ← projectiveDet_mulVecBilin, ← hu, LinearMap.projectiveDet_eq_det]
  -- `hc` is an equality of morphisms of `Rⁿ`; composites and sums of morphisms of right modules are
  -- by definition those of the underlying linear maps
  exact congrArg (fun f : free R (Fin n) ⟶ free R (Fin n) ↦ (LinearMap.det f.hom.hom).unop) hc

end TauCeti.FiniteProjectiveRight

/-! ### The action of `K₀` -/

namespace TauCeti.AlgebraicK1

open FiniteProjectiveModules

section Self

variable {R : Type u} [CommRing R]

/-- `TauCeti.AlgebraicK1.toAdditive_det_smul` for `B = A`. -/
private theorem toAdditive_det_smul_self
    (r : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) (x : Additive (AlgebraicK1 R)) :
    (det R).toAdditive (r • x) = rank R r • (det R).toAdditive x := by
  refine Units.eq_locallyConstant_smul_iff.2 fun p ↦ ?_
  let A := Localization.AtPrime p.asIdeal
  have h := toAdditive_map_smul (Algebra.ofId R A) r x
  rw [← finiteProjectiveModulesSplitK0Extend_smul (A' := A) (B := A) r,
    finiteProjectiveModulesSplitK0Extend_atPrime, Int.cast_smul_eq_zsmul] at h
  simpa [-map_smul] using congrArg (fun y ↦ det A y.toMul) h

end Self

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- **The determinant of the action of `K₀` on `K₁`.** Let `B` be a commutative algebra over a
commutative ring `A`. For `r ∈ K₀(A)` and `x ∈ K₁(B)`,
`det (r • x) = (det x) ^ rank r`, where the exponent is the rank of `r`, a locally constant function
on `Spec A`, pulled back to `Spec B`. -/
theorem toAdditive_det_smul (r : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory)
    (x : Additive (AlgebraicK1 B)) :
    (det B).toAdditive (r • x) =
      (rank A r).comap ⟨PrimeSpectrum.comap (algebraMap A B), PrimeSpectrum.continuous_comap _⟩ •
        (det B).toAdditive x := by
  rw [← finiteProjectiveModulesSplitK0Extend_smul (A' := B) r x, toAdditive_det_smul_self,
    rank_extend]

/-- The class of a finitely generated projective module of constant rank `n` acts on determinants by
`u ↦ uⁿ`. In particular an invertible module acts trivially on determinants. -/
theorem toAdditive_det_splitK0_of_smul {P : (finiteProjectiveModules A).FullSubcategory} {n : ℕ}
    (hP : ∀ p, Module.rankAtStalk (R := A) P.obj p = n) (x : Additive (AlgebraicK1 B)) :
    (det B).toAdditive (SplitK0.of.{u} P • x) = n • (det B).toAdditive x := by
  rw [toAdditive_det_smul, ← natCast_zsmul, ← Units.const_locallyConstant_smul]
  congr 1
  ext p
  simp [hP]

/-- The action of `K₀(A)` on `K₁(B)` preserves `SK₁(B)`. -/
theorem smul_mem_specialAlgebraicK1 (r : SplitK0.{u} (finiteProjectiveModules A).FullSubcategory)
    {x : Additive (AlgebraicK1 B)} (hx : x.toMul ∈ specialAlgebraicK1 B) :
    (r • x).toMul ∈ specialAlgebraicK1 B := by
  rw [mem_specialAlgebraicK1_iff] at hx ⊢
  have h := toAdditive_det_smul r x
  rw [MonoidHom.toAdditive_apply_apply, MonoidHom.toAdditive_apply_apply, hx, ofMul_one,
    smul_zero] at h
  exact ofMul_eq_zero.1 h

end TauCeti.AlgebraicK1

/-! ### The transfer -/

namespace RingHom

section Projective

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S]

/-- **The determinant of a restriction of scalars.** For an endomorphism `a` of a finitely generated
projective right `S`-module, the determinant of `a` over `R` is the norm from `S` to `R` of its
determinant over `S`. -/
theorem unop_projectiveDet_finiteProjectiveModulesRestrictScalars_map
    {X : FiniteProjectiveRight S} (a : X ⟶ X)
    (hfin : letI := (RingHom.op (algebraMap R S)).toModule; Module.Finite Rᵐᵒᵖ Sᵐᵒᵖ)
    (hproj : letI := (RingHom.op (algebraMap R S)).toModule; Module.Projective Rᵐᵒᵖ Sᵐᵒᵖ) :
    (LinearMap.projectiveDet (((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalars
      hfin hproj).map a).hom.hom).unop =
        Algebra.projectiveNorm R (LinearMap.projectiveDet a.hom.hom).unop := by
  let F := (RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalars hfin hproj
  let i := (RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj
  -- Regard `X` as a left module over `S` and over `R`. The identity is semilinear from these left
  -- modules to the given right module over `S` and to its restriction of scalars to `R`.
  let : Module S X.obj := Module.compHom _ (RingEquiv.toOpposite S : S →+* Sᵐᵒᵖ)
  let : Module R X.obj := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S X.obj := .of_algebraMap_smul fun _ _ ↦ rfl
  let eS : X.obj ≃ₛₗ[(RingEquiv.toOpposite S : S →+* Sᵐᵒᵖ)] X.obj :=
    { AddEquiv.refl X.obj with map_smul' := fun _ _ ↦ rfl }
  let eR₀ : X.obj ≃ₛₗ[(RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)]
      (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj X.obj :=
    { AddEquiv.refl X.obj with map_smul' := fun _ _ ↦ rfl }
  let eR : X.obj ≃ₛₗ[(RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)] (F.obj X).obj :=
    eR₀.trans (i.app X).symm.toLinearEquiv
  have : Module.Finite S X.obj := .of_surjective eS.symm.toLinearMap eS.symm.surjective
  have : Module.Projective S X.obj := .of_equiv eS.symm
  have : Module.Finite R X.obj := .trans S _
  have : Module.Projective R X.obj := .trans R S _
  let f : Module.End S X.obj :=
    { a.hom.hom.toAddMonoidHom with
      map_smul' := fun s x ↦ map_smul a.hom.hom (MulOpposite.op s) x }
  have hS := LinearMap.projectiveDet_eq_of_semilinearEquiv eS f a.hom.hom fun _ ↦ rfl
  have hR := LinearMap.projectiveDet_eq_of_semilinearEquiv eR (f.restrictScalars R)
    (F.map a).hom.hom fun x ↦ (congr(($(i.inv.naturality a)).hom (eR₀ x))).symm
  rw [hR, hS, LinearMap.projectiveDet_restrictScalars]
  simp

/-- **The determinant of the transfer is the norm of the determinant.** For a commutative
`R`-algebra `S` which is finitely generated and projective as an `R`-module,
`det (f_* x) = N_{S/R} (det x)`, for the norm `Algebra.projectiveNorm` of a finite projective
algebra. -/
@[simp]
theorem det_algebraicK1Transfer (x : AlgebraicK1 S) :
    AlgebraicK1.det R ((algebraMap R S).algebraicK1Transfer (finite_op_algebraMap_iff.2 ‹_›)
        (projective_op_algebraMap_iff.2 ‹_›) x) =
      Units.map (Algebra.projectiveNorm R) (AlgebraicK1.det S x) := by
  have : Nonempty (FiniteProjectiveRight S) := ⟨FiniteProjectiveRight.free S (Fin 0)⟩
  obtain ⟨y, rfl⟩ : ∃ y, (FiniteProjectiveRight.bassK1Equiv S y).toMul = x :=
    (Additive.toMul.surjective.comp (FiniteProjectiveRight.bassK1Equiv S).surjective) x
  obtain ⟨X, a, rfl⟩ := BassK1.exists_eq_of y
  ext
  rw [algebraicK1Transfer_toMul_bassK1Equiv_of, Units.coe_map,
    FiniteProjectiveRight.val_det_toMul_bassK1Equiv_of,
    FiniteProjectiveRight.val_det_toMul_bassK1Equiv_of, Functor.mapIso_hom,
    unop_projectiveDet_finiteProjectiveModulesRestrictScalars_map]

/-- **Transfer after extension of scalars on determinants.** For a commutative `R`-algebra `S` which
is finitely generated and projective as an `R`-module, the determinant of the transfer of the image
of `x ∈ K₁(R)` is `(det x) ^ [S : R]`, where the degree `[S : R]` is the rank of the `R`-module `S`,
a locally constant function on `Spec R`. -/
theorem toAdditive_det_algebraicK1Transfer_map (x : Additive (AlgebraicK1 R)) :
    (AlgebraicK1.det R).toAdditive (((algebraMap R S).algebraicK1Transfer
        (finite_op_algebraMap_iff.2 ‹_›) (projective_op_algebraMap_iff.2 ‹_›)).toAdditive
          ((AlgebraicK1.map (algebraMap R S)).toAdditive x)) =
      FiniteProjectiveModules.rank R (SplitK0.of.{u} (FiniteProjectiveModules.of R S)) •
        (AlgebraicK1.det R).toAdditive x := by
  rw [algebraicK1Transfer_map, AlgebraicK1.toAdditive_det_smul_self]

end Projective

section Free

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Free R S]

/-- For a free `R`-algebra `S` of finite rank, the determinant of the transfer is Mathlib's norm
`Algebra.norm R` of the determinant. -/
theorem det_algebraicK1Transfer_of_free (x : AlgebraicK1 S) :
    AlgebraicK1.det R ((algebraMap R S).algebraicK1Transfer (finite_op_algebraMap_iff.2 ‹_›)
        (projective_op_algebraMap_iff.2 inferInstance) x) =
      Units.map (Algebra.norm R : S →* R) (AlgebraicK1.det S x) := by
  ext
  simp [Algebra.projectiveNorm_eq_norm]

/-- For a free `R`-algebra `S` of rank `d`, the determinant of the transfer of the image of
`x ∈ K₁(R)` is `(det x)ᵈ`. -/
theorem det_algebraicK1Transfer_map_of_free (x : AlgebraicK1 R) :
    AlgebraicK1.det R ((algebraMap R S).algebraicK1Transfer (finite_op_algebraMap_iff.2 ‹_›)
        (projective_op_algebraMap_iff.2 inferInstance) (AlgebraicK1.map (algebraMap R S) x)) =
      AlgebraicK1.det R x ^ Module.finrank R S := by
  rw [det_algebraicK1Transfer_of_free]
  ext
  simp [Algebra.norm_algebraMap]

end Free

end RingHom
