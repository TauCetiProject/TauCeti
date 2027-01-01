/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.Sites.Fppf.SheafLift
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.UnitRoots
import TauCeti.AlgebraicGeometry.Sites.Fppf.Field
import TauCeti.CategoryTheory.Sites.HomRat
import TauCeti.FieldTheory.RatFunc.Degree

/-!
# Example: the lift to fppf coefficients does not preserve epimorphisms

Let `D` be the sheaf of abelian groups `T ↦ Hom(ℚ, Γ(T, O_T)ˣ)` on the big fpqc site of a scheme
`S`: a section is a compatible system of roots of a unit. For `S = Spec k` its sections over
`Spec A` are the `k`-algebra homomorphisms `k[ℚ] ⟶ A`. Evaluation at `1 ∈ ℚ` is a morphism
`D ⟶ 𝔾_m`, dual to the inclusion `ℤ ⊆ ℚ`.

* It is an epimorphism of fpqc sheaves over every scheme `S`. A unit on `T` is a morphism from `T`
  to `Spec ℤ[ℤ]`, and it acquires a compatible system of roots on the pullback of `Spec ℤ[ℚ]`, which
  is faithfully flat over `Spec ℤ[ℤ]` (`AlgebraicGeometry.Scheme.exists_flat_surjective_ratHom`).
* Its lift to fppf coefficients (`AlgebraicGeometry.Scheme.fppfSheafLift`) is not an epimorphism
  over a field `k`. Otherwise the unit `t` on `Spec k(t)` would have a compatible system of roots in
  a finite extension `L` of `k(t)`. If `rⁿ = t` in `L`, the degree in `t` of the norm of `r` is
  `[L : k(t)] / n`, which is not an integer for `n = [L : k(t)] + 1`.

So the hypothesis of local surjectivity for the fppf topology in
`AlgebraicGeometry.Scheme.shortExact_map_fppfSheafLift` cannot be dropped.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.FppfSheafLiftExamples

universe u

variable (S : Scheme.{u})

/-- The sheaf `T ↦ Hom(ℚ, Γ(T, O_T)ˣ)` of compatible systems of roots of units, on the big fpqc site
of `S`. -/
noncomputable def ratGm : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u} :=
  ⟨(Gm S).obj.homRatFunctor, (Gm S).property.homRatFunctor⟩

/-- The sections of `ratGm` over `T` are the homomorphisms from `ℚ` to `𝔾_m(T)`. -/
noncomputable def ratGmObjEquiv (T : Over S) :
    (ratGm S).obj.obj (op T) ≃+ (ℚ →+ (Gm S).obj.obj (op T)) :=
  AddEquiv.refl _

variable {S} in
/-- Sections of `ratGm` are restricted by composing with the restriction maps of `𝔾_m`. -/
@[simp]
lemma ratGmObjEquiv_map_apply {T T' : Over S} (f : T' ⟶ T) (r : (ratGm S).obj.obj (op T)) (q : ℚ) :
    ratGmObjEquiv S T' ((ratGm S).obj.map f.op r) q =
      (Gm S).obj.map f.op (ratGmObjEquiv S T r q) :=
  (rfl)

/-- Evaluation at `1`, the morphism `Hom(ℚ, 𝔾_m) ⟶ 𝔾_m` dual to the inclusion `ℤ ⊆ ℚ`. -/
noncomputable def ratGmEval : ratGm S ⟶ Gm S where
  hom := (Gm S).obj.evalRatNatTrans 1

/-- `ratGmEval` sends a section `r`, regarded as a homomorphism from `ℚ`, to `r(1)`. -/
@[simp]
lemma ratGmEval_hom_app_apply (T : Over S) (r : (ratGm S).obj.obj (op T)) :
    (ratGmEval S).hom.app (op T) r = ratGmObjEquiv S T r 1 :=
  Functor.evalRatNatTrans_app_apply (Gm S).obj 1 (op T) (ratGmObjEquiv S T r)

section Spec

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The spectrum of a `k`-algebra, as a scheme over `Spec k`. -/
noncomputable abbrev specOver : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- **Sections of `Hom(ℚ, 𝔾_m)` over `Spec A` are the `k`-algebra homomorphisms `k[ℚ] ⟶ A`**, for a
`k`-algebra `A`. -/
noncomputable def ratGmObjSpecEquiv :
    (ratGm (Spec (.of k))).obj.obj (op (specOver k A)) ≃
      (MonoidAlgebra k (Multiplicative ℚ) →ₐ[k] A) :=
  let e : (ratGm (Spec (.of k))).obj.obj (op (specOver k A)) ≃+ (ℚ →+ Additive Aˣ) :=
    (ratGmObjEquiv _ (specOver k A)).trans
      (gmObjSpecEquiv (Spec (.of k)) (.of A) (specOver k A).hom).addMonoidHomCongrRight
  (e.toEquiv.trans AddMonoidHom.toMultiplicativeLeft).trans DiagonalizableGroup.pointEquiv.symm

variable {k A}

/-- The homomorphism `k[ℚ] ⟶ A` of a section `r` sends the basis element of `q` to `r(q)`. -/
lemma ratGmObjSpecEquiv_apply_of (r : (ratGm (Spec (.of k))).obj.obj (op (specOver k A))) (q : ℚ) :
    ratGmObjSpecEquiv k A r (MonoidAlgebra.of k _ (Multiplicative.ofAdd q)) =
      ((gmObjSpecEquiv (Spec (.of k)) (.of A) (specOver k A).hom
        (ratGmObjEquiv _ (specOver k A) r q)).toMul : A) := by
  rw [ratGmObjSpecEquiv, Equiv.trans_apply, DiagonalizableGroup.pointEquiv_symm_apply,
    MonoidAlgebra.of_apply, DiagonalizableGroup.point_single_one]
  simp

/-- Evaluation at `1` is composition with `k[ℤ] ⟶ k[ℚ]`: the unit it gives is the image of the
coordinate of `k[ℤ]`, the basis element of `1`. -/
lemma coe_gmObjSpecEquiv_ratGmEval (r : (ratGm (Spec (.of k))).obj.obj (op (specOver k A))) :
    ((gmObjSpecEquiv (Spec (.of k)) (.of A) (specOver k A).hom
        ((ratGmEval _).hom.app (op (specOver k A)) r)).toMul : A) =
      ratGmObjSpecEquiv k A r (MonoidAlgebra.of k _ (Multiplicative.ofAdd 1)) := by
  rw [ratGmObjSpecEquiv_apply_of, ratGmEval_hom_app_apply]

end Spec

/-- A compatible system of roots of the unit `s` after pullback along `f` puts `f` in the image
sieve of evaluation at `s`. -/
private lemma imageSieve_ratGmEval {T T' : Over S} (f : T' ⟶ T) (s : Γ(T.left, ⊤)ˣ)
    (r : ℚ →+ Additive Γ(T'.left, ⊤)ˣ)
    (hr : (r 1).toMul = Units.map f.left.appTop.hom.toMonoidHom s) :
    Presheaf.imageSieve (ratGmEval S).hom (F := (ratGm S).obj) (G := (Gm S).obj)
      (Additive.ofMul s) f :=
  ⟨(ratGmObjEquiv S T').symm r, (ratGmEval_hom_app_apply S T' _).trans <|
    (DFunLike.congr_fun ((ratGmObjEquiv S T').apply_symm_apply r) 1).trans <|
      (congrArg Additive.ofMul hr).trans (Gm_map_apply S f (Additive.ofMul s)).symm⟩

section Fpqc

/-- **`Hom(ℚ, 𝔾_m) ⟶ 𝔾_m` is an epimorphism of fpqc sheaves**, over every scheme. -/
instance epi_ratGmEval : Epi (ratGmEval S) := by
  have : Sheaf.IsLocallySurjective (ratGmEval S) := ⟨fun {T} s ↦ by
    obtain ⟨Y, f, _, _, _, r, hr⟩ := exists_flat_surjective_ratHom (X := T.left) s.toMul
    refine (GrothendieckTopology.mem_over_iff _ _).2 (fpqcTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck f.singleton_mem_fpqcPrecoverage))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    rw [Sieve.overEquiv_iff]
    exact imageSieve_ratGmEval S _ _ r hr⟩
  infer_instance

end Fpqc

section Fppf

open RatFunc

variable (k : Type u) [Field k]

/-- **The fppf lift of `Hom(ℚ, 𝔾_m) ⟶ 𝔾_m` is not an epimorphism** over a field. -/
theorem not_epi_map_ratGmEval :
    ¬ Epi ((fppfSheafLift (Spec (.of k))).map (ratGmEval (Spec (.of k)))) := by
  intro h
  let p : Spec (.of (RatFunc k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k)))
  let t : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let s := (gmObjSpecEquiv (Spec (.of k)) (.of (RatFunc k)) p).symm (Additive.ofMul t)
  have hs := ((Sheaf.isLocallySurjective_iff_epi' _ _).2 h).imageSieve_mem (U := Over.mk p)
    (fppfSheafLiftObjEquiv _ (Gm _) _ (ULift.up s))
  obtain ⟨L, _, _, _, r₀, hr₀⟩ := exists_finite_extension_of_mem_fppfTopology_over _ p hs
  obtain ⟨⟨r⟩, rfl⟩ := (fppfSheafLiftObjEquiv _ (ratGm _) _).surjective r₀
  have hr : ratGmObjEquiv _ _ r 1 = (Gm (Spec (.of k))).obj.map (Over.homMk (Spec.map
      (CommRingCat.ofHom (algebraMap (RatFunc k) L))) : Over.mk (_ ≫ p) ⟶ Over.mk p).op s := by
    rw [fppfSheafLift_map_hom_app_apply, fppfSheafLift_obj_map_apply] at hr₀
    exact (ratGmEval_hom_app_apply _ _ r).symm.trans
      (ULift.up_injective ((fppfSheafLiftObjEquiv _ (Gm _) _).injective hr₀))
  let n := Module.finrank (RatFunc k) L + 1
  let e := gmObjSpecEquiv (Spec (.of k)) (.of L)
    (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k) L)) ≫ p)
  let r' : ℚ →+ Additive Lˣ := e.toAddMonoidHom.comp (ratGmObjEquiv _ _ r)
  have hr' : ((r' 1).toMul : L) = algebraMap (RatFunc k) L RatFunc.X := by
    refine (congrArg (fun x ↦ ((e x).toMul : L)) hr).trans
      ((coe_gmObjSpecEquiv_map_apply _ _ (CommRingCat.ofHom (algebraMap _ L)) rfl s).trans ?_)
    rw [AddEquiv.apply_symm_apply, toMul_ofMul, Units.val_mk0, CommRingCat.ofHom_apply]
  refine Nat.not_dvd_of_pos_of_lt Module.finrank_pos (Nat.lt_succ_self _)
    (dvd_finrank_of_pow_eq_algebraMap_X (k := k) (n := n) (r := ((r' (1 / n)).toMul : L)) ?_)
  rw [← hr', ← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]

/-- **`fppfSheafLift` does not preserve epimorphisms.** -/
theorem not_preservesEpimorphisms_fppfSheafLift :
    ¬ (fppfSheafLift (Spec (.of k))).PreservesEpimorphisms := fun _ ↦
  not_epi_map_ratGmEval k inferInstance

end Fppf

end TauCeti.AlgebraicGeometry.FppfSheafLiftExamples
