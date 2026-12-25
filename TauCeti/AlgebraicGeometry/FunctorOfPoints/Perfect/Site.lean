/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic

/-!
# The Zariski topology on perfect algebras

Let `p` be a prime and `R` a commutative ring. A functor on the perfect `R`-algebras of
characteristic `p` is regarded as a presheaf on the opposite category, which carries the topology
induced by the Zariski topology on `R`-algebras. The principal localizations of a perfect algebra
are perfect, so a sieve on `A` is covering exactly when every maximal ideal of `A` misses some `a`
such that the sieve contains all maps out of `A` which invert `a`.

For a ring map `f : R₀ → R`, a Zariski sheaf on `R₀`-algebras restricts along `f` to a Zariski sheaf
on perfect `R`-algebras. Here `R₀` is an arbitrary ring; for instance `f` may be `W(R) → R`.

## Main definitions

* `TauCeti.CommAlgCat.perfectZariskiTopology p R`: the Zariski topology on the opposite of the
  category of perfect `R`-algebras of characteristic `p`.

## Main results

* `TauCeti.CommAlgCat.mem_perfectZariskiTopology_iff`: covering sieves in terms of maximal ideals.
* `TauCeti.CommAlgCat.isContinuous_isPerfectFpAlgebra_ι_comp_restrictScalars_op`: restriction
  of scalars from perfect `R`-algebras to `R₀`-algebras is continuous.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.
* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017).
-/

public section

open CategoryTheory Opposite CommAlgCat TensorProduct

universe u

namespace TauCeti.CommAlgCat

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]

/-- In a Zariski covering sieve of a perfect algebra, the members which factor through a member with
perfect target still form a covering sieve, since the principal localizations of a perfect algebra
are perfect. -/
instance locallyCoverDense_isPerfectFpAlgebra_ι_op :
    (isPerfectFpAlgebra.{u} (R := R) p).ι.op.LocallyCoverDense (zariskiTopology R) where
  functorPushforward_functorPullback_mem A T := by
    obtain ⟨n, f, hf, hT⟩ := exists_away_of_mem_zariskiTopology T.property
    exact mem_zariskiTopology_of_away_mem (A := A.unop.obj) f hf fun i ↦
      ⟨op (PerfectFpAlgCat.away A.unop (f i)), (PerfectFpAlgCat.toAway A.unop (f i)).op, 𝟙 _, hT i,
        (Category.id_comp _).symm⟩

/-- The Zariski topology on the opposite of the category of perfect `R`-algebras of characteristic
`p`: a sieve is covering when it generates a Zariski covering sieve of `R`-algebras. -/
def perfectZariskiTopology : GrothendieckTopology (PerfectFpAlgCat.{u} p R)ᵒᵖ :=
  (isPerfectFpAlgebra p).ι.op.restrictedTopology (zariskiTopology R)

variable {p R}

/-- A sieve on a perfect algebra `A` is covering exactly when every maximal ideal of `A` misses some
`a` such that the sieve contains all maps from `A` which invert `a`. -/
theorem mem_perfectZariskiTopology_iff {A : PerfectFpAlgCat.{u} p R} {S : Sieve (op A)} :
    S ∈ perfectZariskiTopology p R (op A) ↔ ∀ m : Ideal A.obj, m.IsMaximal →
      ∃ a ∉ m, ∀ ⦃T : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ T), IsUnit (φ.hom a) → S φ.op := by
  rw [perfectZariskiTopology, Functor.mem_restrictedTopology_iff]
  refine (mem_zariskiTopology_iff_forall_isMaximal (A := A.obj)).trans <|
    forall₂_congr fun m _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨B, g, h, hg, hgh⟩ T φ hφ
    obtain ⟨φ', rfl, _⟩ := PerfectFpAlgCat.existsUnique_toAway_comp_eq_iff.2 hφ
    have : A.toAway a = g.unop ≫ ObjectProperty.homMk (X := B.unop) (Y := A.away a) h.unop :=
      ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop hgh)
    rw [this, Category.assoc]
    exact S.downward_closed hg _
  · intro h
    exact ⟨op (A.away a), (A.toAway a).op, 𝟙 _, h _ (A.isUnit_toAway_hom_apply a),
      (Category.id_comp _).symm⟩

/-! ### Continuity of the forgetful functors -/

section Continuous

variable {R₀ : Type u} [CommRing R₀] (f : R₀ →+* R)

variable (p) in
/-- Restriction of scalars along `f : R₀ → R`, from perfect `R`-algebras of characteristic `p` to
all `R₀`-algebras, sends covering sieves to covering sieves. -/
theorem coverPreserving_isPerfectFpAlgebra_ι_comp_restrictScalars_op :
    CoverPreserving (perfectZariskiTopology p R) (zariskiTopology R₀)
      ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f).op where
  cover_preserve {A S} hS := by
    refine (mem_zariskiTopology_iff_forall_isMaximal
      (A := restrictScalarsObj f A.unop.obj)).2 fun m hm ↦ ?_
    obtain ⟨a, ham, ha⟩ := mem_perfectZariskiTopology_iff.1 hS m hm
    refine ⟨a, ham, ?_⟩
    obtain ⟨r, hr⟩ := exists_restrictScalars_map_principalLocalizationMap_comp_eq f a
      (principalLocalizationMap (restrictScalarsObj f A.unop.obj) a)
      (isUnit_principalLocalizationMap_apply _)
    exact ⟨op (PerfectFpAlgCat.away A.unop a), (PerfectFpAlgCat.toAway A.unop a).op, r.op,
      ha _ (PerfectFpAlgCat.isUnit_toAway_hom_apply A.unop a), congrArg Quiver.Hom.op hr.symm⟩

/-- Restriction of scalars along `f : R₀ → R`, from perfect `R`-algebras of characteristic `p` to
all `R₀`-algebras, preserves compatible families: a family of points of a Zariski sheaf on
`R₀`-algebras which is compatible on perfect `R`-algebras is compatible on all `R₀`-algebras. -/
theorem compatiblePreserving_isPerfectFpAlgebra_ι_comp_restrictScalars_op :
    CompatiblePreserving (zariskiTopology R₀)
      ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f).op where
  compatible F A S x hx B C D g h φ ψ hφ hψ H := by
    -- The two maps to `D` factor through `B ⊗[A] C`, which is perfect as `A`, `B` and `C` are.
    let φ' : A.unop ⟶ B.unop := φ.unop
    let ψ' : A.unop ⟶ C.unop := ψ.unop
    let g' : restrictScalarsObj f B.unop.obj ⟶ D.unop := g.unop
    let h' : restrictScalarsObj f C.unop.obj ⟶ D.unop := h.unop
    have H' (a : A.unop.obj) : g'.hom (φ'.hom.hom a) = h'.hom (ψ'.hom.hom a) :=
      congr($(H).unop.hom a)
    let := (φ'.hom.hom : A.unop.obj →+* B.unop.obj).toAlgebra
    let := (ψ'.hom.hom : A.unop.obj →+* C.unop.obj).toAlgebra
    let := ((g'.hom : _ →+* D.unop).comp (φ'.hom.hom : A.unop.obj →+* B.unop.obj)).toAlgebra
    have : IsScalarTower R A.unop.obj B.unop.obj := .of_algHom φ'.hom.hom
    have : IsScalarTower R A.unop.obj C.unop.obj := .of_algHom ψ'.hom.hom
    let P : PerfectFpAlgCat.{u} p R := ⟨_, A.unop.property.tensorProduct B.unop.obj C.unop.obj
      B.unop.property.perfectRing C.unop.property.perfectRing⟩
    let i : B.unop ⟶ P := ObjectProperty.homMk (ofHom Algebra.TensorProduct.includeLeft)
    let j : C.unop ⟶ P := ObjectProperty.homMk
      (ofHom ((Algebra.TensorProduct.includeRight :
        C.unop.obj →ₐ[A.unop.obj] B.unop.obj ⊗[A.unop.obj] C.unop.obj).restrictScalars R))
    let l : B.unop.obj ⊗[A.unop.obj] C.unop.obj →ₐ[A.unop.obj] D.unop :=
      Algebra.TensorProduct.productMap { (g'.hom : _ →+* D.unop) with commutes' _ := rfl }
        { (h'.hom : _ →+* D.unop) with commutes' a := (H' a).symm }
    have hl (b : B.unop.obj) : l (b ⊗ₜ 1) = g'.hom b := by
      exact Algebra.TensorProduct.productMap_left_apply _ _ b
    have hl' (c : C.unop.obj) : l (1 ⊗ₜ c) = h'.hom c := by
      exact Algebra.TensorProduct.productMap_right_apply _ _ c
    let k : restrictScalarsObj f P.obj ⟶ D.unop :=
      restrictScalarsHomMk f (A := P.obj) (l : _ →+* D.unop) (RingHom.ext fun r ↦
        (hl _).trans (g'.hom.commutes r))
    have hk (z : P.obj) : k.hom z = l z := restrictScalarsHomMk_hom_apply f (A := P.obj) _ _ z
    have hij : i.op ≫ φ = j.op ≫ ψ := by
      refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ?_)
      ext a
      exact (Algebra.TensorProduct.algebraMap_apply _).symm.trans
        (Algebra.TensorProduct.algebraMap_apply' _)
    have hg : g = k.op ≫ ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f).op.map i.op :=
      Quiver.Hom.unop_inj (by ext b; exact ((hk _).trans (hl b)).symm)
    have hh : h = k.op ≫ ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f).op.map j.op :=
      Quiver.Hom.unop_inj (by ext c; exact ((hk _).trans (hl' c)).symm)
    rw [hg, hh, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
    exact congrArg (F.obj.map k.op.op) (hx i.op j.op hφ hψ hij)

/-- Restriction of scalars along `f : R₀ → R` is a continuous functor from perfect `R`-algebras of
characteristic `p` to `R₀`-algebras. -/
instance isContinuous_isPerfectFpAlgebra_ι_comp_restrictScalars_op :
    ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f).op.IsContinuous
      (perfectZariskiTopology p R) (zariskiTopology R₀) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_isPerfectFpAlgebra_ι_comp_restrictScalars_op f)
    (coverPreserving_isPerfectFpAlgebra_ι_comp_restrictScalars_op p f)

end Continuous

end TauCeti.CommAlgCat
