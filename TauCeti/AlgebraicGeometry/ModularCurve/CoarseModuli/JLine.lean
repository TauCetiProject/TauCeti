/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.FullLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm.WeightZero
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Geom
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Glue
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.ChangeOfBase
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Invariant.Ext
import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass

/-!
# The coarse `j`-line

The coarse moduli scheme of elliptic curves over a commutative ring `R` is the affine line
`Spec R[j]`, and the morphism classifying an elliptic curve is its `j`-invariant (Katz–Mazur 8.2.1).
Nothing is assumed about `R`: the primes `2` and `3` need not be invertible, and `R` need not be
reduced or noetherian. This does not follow from the case `R = ℤ`, because the formation of coarse
moduli schemes does not commute with arbitrary base change.

## Outline of the proof

A *natural function* on elliptic curves assigns to every elliptic curve `E/S` over an `R`-scheme `S`
a function on `S`, compatibly with base change. Its value at the universal Weierstrass equation over
`R`-algebras is invariant under changes of variables, so it is a polynomial `p(j)` by
`TauCeti.WeierstrassCurve.modularFunctions_eq_range_aeval_j`. Every elliptic curve is Zariski
locally given by a Weierstrass equation, so the natural function is `p(j)` on all elliptic curves
(`EllObj.existsUnique_toJLine_appTop_eq`).

There is a coarse moduli scheme `M` for the trivial moduli problem, affine over `R`
(`ModuliProblem.exists_coarseModuliData`), and the `j`-invariant gives a morphism `M ⟶ Spec R[j]`.
The functions on `M` are natural functions on elliptic curves, so this is a morphism of affine
schemes which is bijective on functions, hence an isomorphism. Therefore `Spec R[j]` has the
universal property of `M` for morphisms to arbitrary schemes.

Katz and Mazur instead present `M` as a quotient of the moduli schemes of level `3` and level `4`
structures or of Legendre curves. Here these enter only through the existence of `M`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.existsUnique_toJLine_appTop_eq`: every natural function on
  elliptic curves over `R`-schemes is a unique polynomial in the `j`-invariant.
* `TauCeti.AlgebraicGeometry.EllObj.existsUnique_toJLine_desc`: every natural family of morphisms
  from the bases of elliptic curves to a scheme factors uniquely through `Spec R[j]`.
* `TauCeti.AlgebraicGeometry.EllObj.invariant_eq_of_j_eq`: over any base scheme, natural families of
  morphisms take equal values at elliptic curves with the same `j`-invariant.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.jLine`: `Spec R[j]` is the coarse moduli scheme of
  every moduli problem with exactly one level structure on each elliptic curve.
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_coarseModuliData_gamma_one` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.exists_coarseModuliData_gamma_one_of_ring`: the case of
  `[Γ(1)]`, in terms of the `j`-line `Spec ℤ[j]`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §8.1 and 8.2.1.
* J. Igusa, *Fiber systems of Jacobian varieties III*, Amer. J. Math. 81 (1959), §2.
-/

public section

open CategoryTheory MonoidalCategory Limits Opposite AlgebraicGeometry Polynomial TensorProduct
open WeierstrassCurve WeierstrassCurve.Universal TauCeti.WeierstrassCurve

-- `Localization` carries a second `ℤ`-algebra structure; `modularFunctions` uses this one.
attribute [local instance high] Ring.toIntAlgebra

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllObj

variable (R : Type u) [CommRing R]

variable {R} in
/-- The classifying morphisms to the relative `j`-line are compatible with the arrows of `Ell/R`. -/
@[reassoc (attr := simp)]
theorem Hom.base_comp_toJLine {X Y : EllObj (Spec (.of R))} (f : X ⟶ Y) :
    f.base ≫ Y.curve.toJLine Y.structureMap = X.curve.toJLine X.structureMap := by
  rw [EllipticCurveGeom.comp_toJLine Y.structureMap f.isPullback, f.base_structureMap]

section Function

variable (a : ∀ X : EllObj (Spec (.of R)), Γ(X.base, ⊤))
  (ha : ∀ {W X : EllObj (Spec (.of R))} (f : W ⟶ X), f.base.appTop (a X) = a W)

/-- The function on Weierstrass equations given by a natural function on elliptic curves. -/
private noncomputable def toWeierstrassFunction : R ⊗[ℤ] EllipticRing :=
  (Scheme.ΓSpecIso (.of (R ⊗[ℤ] EllipticRing))).hom
    (a ⟨_, Spec.map (CommRingCat.ofHom (algebraMap R _)),
      (ellipticCurveOver R).toEllipticCurveGeom⟩)

include ha

/-- A natural function takes the value `evalElliptic` at a Weierstrass equation. -/
private theorem evalElliptic_toWeierstrassFunction {S : Type u} [CommRing S] [Algebra R S]
    (W : WeierstrassCurve S) [W.IsElliptic] :
    a ⟨_, Spec.map (CommRingCat.ofHom (algebraMap R S)), W.toEllipticCurveGeom⟩ =
      (Scheme.ΓSpecIso (.of S)).inv (W.evalElliptic R (toWeierstrassFunction R a)) := by
  -- the values at equal equations over equal structure morphisms agree
  have congr {b b' : Spec (.of S) ⟶ Spec (.of R)} {W W' : WeierstrassCurve S} [W.IsElliptic]
      [W'.IsElliptic] (hb : b = b') (hW : W = W') :
      a ⟨_, b, W.toEllipticCurveGeom⟩ = a ⟨_, b', W'.toEllipticCurveGeom⟩ := by
    subst hb hW
    rfl
  have h := ha ((ellipticCurveOver R).mapEllObjHom
    (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[ℤ] EllipticRing))))
    (W.evalElliptic R : R ⊗[ℤ] EllipticRing →+* S))
  rw [congr (Spec.map_algHom_comp_map_algebraMap (W.evalElliptic R))
    (W.map_evalElliptic_ellipticCurveOver R), mapEllObjHom_base] at h
  have h' := Spec.map_appTop_ΓSpecIso_inv (CommRingCat.ofHom
    (W.evalElliptic R : R ⊗[ℤ] EllipticRing →+* S))
    (toWeierstrassFunction R a)
  rw [← h]
  simpa [toWeierstrassFunction] using h'

/-- The value of a natural function at Weierstrass equations is invariant under changes of
variables. -/
private theorem toWeierstrassFunction_mem : toWeierstrassFunction R a ∈ modularFunctions R := by
  refine mem_modularFunctions_iff.mpr fun S _ _ W _ C ↦ ?_
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).inv).1
  rw [← evalElliptic_toWeierstrassFunction R a ha, ← evalElliptic_toWeierstrassFunction R a ha]
  have h := ha (isoOfPointedIso (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (toEllipticCurveGeomVariableChangeIso (W := W) (C := C) rfl) (by simp) (by simp)).hom
  rw [isoOfPointedIso_hom_base, Scheme.Hom.id_appTop, CommRingCat.id_apply] at h
  exact h.symm

/-- **Natural functions on elliptic curves are polynomials in the `j`-invariant.** Let `a` assign to
every elliptic curve over an `R`-scheme `S` a function on `S`, compatibly with base change. Then
there is a unique polynomial `p` over `R` such that `a` is `p(j)` on every elliptic curve. Here
`p(j)` is the pullback of the function `p` on `Spec R[X]` along `EllipticCurveGeom.toJLine`. -/
theorem existsUnique_toJLine_appTop_eq : ∃! p : R[X], ∀ X : EllObj (Spec (.of R)),
    (X.curve.toJLine X.structureMap).appTop ((Scheme.ΓSpecIso (.of R[X])).inv p) = a X := by
  obtain ⟨p, hp : aeval _ p = _⟩ :=
    (modularFunctions_eq_range_aeval_j R).le (toWeierstrassFunction_mem R a ha)
  have hW {S : Type u} [CommRing S] [Algebra R S] (W : WeierstrassCurve S) [W.IsElliptic]
      (q : R[X]) :
      (W.toEllipticCurveGeom.toJLine (Spec.map (CommRingCat.ofHom (algebraMap R S)))).appTop
        ((Scheme.ΓSpecIso (.of R[X])).inv q) = (Scheme.ΓSpecIso (.of S)).inv (aeval W.j q) := by
    rw [EllipticCurveGeom.toJLine_appTop, j_toEllipticCurveGeom,
      ← Scheme.ΓSpecIso_inv_naturality, aeval_def]
    exact (hom_eval₂ q _ (Scheme.ΓSpecIso (.of S)).inv.hom W.j).symm
  -- a function is a morphism to the affine line over `ℤ`
  let F {S : Scheme.{u}} (x : Γ(S, ⊤)) := (AffineSpace.toSpecMvPolyIntEquiv PUnit).symm fun _ ↦ x
  have hF {S T : Scheme.{u}} (f : S ⟶ T) (x : Γ(T, ⊤)) : f ≫ F x = F (f.appTop x) :=
    AffineSpace.comp_toSpecMvPolyIntEquiv_symm f _
  have hFi {S : Scheme.{u}} : Function.Injective (F (S := S)) :=
    (AffineSpace.toSpecMvPolyIntEquiv PUnit).symm.injective.comp Function.const_injective
  refine ⟨p, fun X ↦ hFi ?_, fun q hq ↦ aeval_ellipticCurveOver_j_injective R ?_⟩
  · refine invariant_ext_of_weierstrassCurve (fun X ↦ F
      ((X.curve.toJLine X.structureMap).appTop ((Scheme.ΓSpecIso (.of R[X])).inv p)))
      (fun X ↦ F (a X)) (fun f ↦ ?_) (fun f ↦ ?_) (fun S _ b W _ ↦ ?_) X
    · rw [← hF, ← hF, f.base_comp_toJLine_assoc]
    · rw [hF, ha]
    · obtain ⟨φ, rfl⟩ := Spec.map_surjective b
      let := φ.hom.toAlgebra
      -- `algebraMap R S` is `φ` by definition, so `hW` and the final `rfl` apply to `Spec.map φ`
      exact congrArg F <| (hW W p).trans <| by
        rw [← evalElliptic_aeval_j R, hp, ← evalElliptic_toWeierstrassFunction R a ha]
        rfl
  · rw [hp]
    apply (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (R ⊗[ℤ] EllipticRing))).inv).1
    rw [← hW, hq ⟨_, _, _⟩]
    simp [toWeierstrassFunction]

end Function

end EllObj

namespace CoarseModuliData

/-- The trivial moduli problem has a coarse moduli scheme `M` such that the morphism
`M ⟶ Spec R[X]` given by the `j`-invariant is an isomorphism. -/
private theorem exists_isIso_classify_comp_eq_toJLine (R : Type u) [CommRing R] :
    ∃ (C : CoarseModuliData (𝟙_ (ModuliProblem (Spec (.of R))))) (φ : C.M ⟶ Spec (.of R[X])),
      IsIso φ ∧ ∀ X α, C.classify X α ≫ φ = X.curve.toJLine X.structureMap := by
  have : MorphismProperty.ContainsIdentities @IsAffineHom.{u} := ⟨fun _ ↦ inferInstance⟩
  obtain ⟨C, _⟩ := ModuliProblem.exists_coarseModuliData (ModuliProblem.RelRepData.tensorUnit
    (Spec (.of R))) (ModuliProblem.RelRepData.hasProperty_tensorUnit _)
  have : IsAffine C.M := isAffine_of_isAffineHom C.structureMap
  obtain ⟨φ, hφ, -⟩ := C.universal (Spec (.of R[X])) (fun X _ ↦ X.curve.toJLine X.structureMap)
    fun f _ ↦ f.base_comp_toJLine.symm
  have hφ' (X α) (z) : (C.classify X α).appTop (φ.appTop z) =
      (X.curve.toJLine X.structureMap).appTop z := by
    rw [← hφ X α, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h (x : Γ(C.M, ⊤)) := EllObj.existsUnique_toJLine_appTop_eq R
    (fun X ↦ (C.classify X PUnit.unit).appTop x) fun f ↦ by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← C.classify_natural]
      -- the trivial problem has one level structure, and its restriction maps fix it
      rfl
  have : IsIso φ.appTop := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun y z hyz ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R[X])).inv).2 y
      obtain ⟨q, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R[X])).inv).2 z
      congr 1
      exact (h _).unique (fun X ↦ (hφ' X _ _).symm) fun X ↦ by rw [hyz, hφ']
    · obtain ⟨p, hp, -⟩ := h x
      exact ⟨_, C.function_ext fun X α ↦ (hφ' X α _).trans (hp X)⟩
  have : IsIso φ := by
    rw [← isIso_comp_right_iff φ (Scheme.isoSpec _).hom, ← Scheme.isoSpec_hom_naturality]
    infer_instance
  exact ⟨C, φ, this, hφ⟩

end CoarseModuliData

/-- **The universal property of the relative `j`-line** (Katz–Mazur 8.2.1). For every commutative
ring `R` and every scheme `T`, a family of morphisms `S ⟶ T`, for the elliptic curves over
`R`-schemes `S`, which is compatible with base change factors uniquely through the morphisms
`S ⟶ Spec R[X]` given by the `j`-invariant. -/
theorem EllObj.existsUnique_toJLine_desc (R : Type u) [CommRing R] {T : Scheme.{u}}
    (t : ∀ X : EllObj (Spec (.of R)), X.base ⟶ T)
    (ht : ∀ {W X : EllObj (Spec (.of R))} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃! k : Spec (.of R[X]) ⟶ T, ∀ X : EllObj (Spec (.of R)),
      X.curve.toJLine X.structureMap ≫ k = t X := by
  obtain ⟨C, φ, _, hφ⟩ := CoarseModuliData.exists_isIso_classify_comp_eq_toJLine R
  refine ⟨inv φ ≫ C.desc (fun X _ ↦ t X) fun f _ ↦ (ht f).symm, fun X ↦ ?_, fun k hk ↦ ?_⟩
  · rw [← hφ X PUnit.unit, Category.assoc, IsIso.hom_inv_id_assoc, C.classify_desc]
  · rw [IsIso.eq_inv_comp]
    exact C.hom_ext fun X α ↦ by rw [← Category.assoc, hφ, hk, C.classify_desc]

/-- **Natural invariants of elliptic curves only depend on the `j`-invariant.** Let `t` assign to
every elliptic curve over a `B`-scheme `S` a morphism from `S` to a scheme `T`, compatibly with base
change. Then `t` takes equal values at elliptic curves over `S` with the same `j`-invariant. -/
theorem EllObj.invariant_eq_of_j_eq {B S T : Scheme.{u}} (t : ∀ X : EllObj B, X.base ⟶ T)
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W) (s : S ⟶ B)
    {E F : EllipticCurveGeom S} (hj : E.j = F.j) : t ⟨S, s, E⟩ = t ⟨S, s, F⟩ := by
  -- over the affine open subschemes of `B`, both values are given by the same function of `j`
  refine Scheme.Cover.hom_ext (B.affineCover.pullback₁ s) _ _ fun i ↦ ?_
  let p := B.affineCover.f i
  obtain ⟨k, hk, -⟩ := existsUnique_toJLine_desc _ (fun X ↦ t ((map p).obj X)) fun f ↦
    ht ((map p).map f)
  have h (E : EllipticCurveGeom S) : pullback.fst s p ≫ t ⟨S, s, E⟩ =
      (E.baseChange (pullback.fst s p)).toJLine (pullback.snd s p) ≫ k :=
    -- `map p` sends `(E/S')` over `s'` to `(E/S')` over `s' ≫ p`, by definition
    (comp_invariant_baseChange t ht E _ pullback.condition).trans (hk ⟨_, pullback.snd s p, _⟩).symm
  have hj' : (E.baseChange (pullback.fst s p)).j = (F.baseChange (pullback.fst s p)).j := by
    simp [hj]
  -- the `i`-th map of the cover `B.affineCover.pullback₁ s` is `pullback.fst s p`, by definition
  exact (h E).trans ((congrArg (· ≫ k)
    ((EllipticCurveGeom.toJLine_eq_iff _ _ _).mpr hj')).trans (h F).symm)

namespace CoarseModuliData

variable {R : Type u} [CommRing R] (P : ModuliProblem (Spec (.of R))) [∀ X, Unique (P.obj X)]

/-- **The coarse `j`-line** (Katz–Mazur 8.2.1). Let `P` be a moduli problem on elliptic curves over
`R`-schemes with exactly one level structure on every elliptic curve, for instance `[Γ(1)]`. Then
the affine line `Spec R[X]` is a coarse moduli scheme for `P`, and the morphism classifying an
elliptic curve is given by its `j`-invariant. -/
@[expose, simps M structureMap classify]
noncomputable def jLine : CoarseModuliData P where
  M := Spec (.of R[X])
  structureMap := Spec.map (CommRingCat.ofHom C)
  classify X _ := X.curve.toJLine X.structureMap
  classify_over X _ := X.curve.toJLine_comp_SpecMap_C X.structureMap
  classify_natural f _ := f.base_comp_toJLine.symm
  universal Z g hg := by
    refine (existsUnique_congr fun k ↦ forall_congr' fun X ↦ Unique.forall_iff).mpr
      (EllObj.existsUnique_toJLine_desc R (fun X ↦ g X default) fun f ↦ ?_)
    rw [← hg, Unique.eq_default (P.map _ _)]
  surjective_algClosed k _ _ t := by
    obtain ⟨E, hE⟩ := EllipticCurveGeom.exists_toJLine_eq t
    exact ⟨_, E, default, hE⟩
  injective_algClosed k _ _ s E E' α α' h := by
    obtain ⟨e, he, h0⟩ := (EllipticCurveGeom.toJLine_eq_iff_exists_iso s E E').mp h
    exact ⟨EllObj.isoOfPointedIso s e he h0, EllObj.isoOfPointedIso_hom_base ..,
      Subsingleton.elim _ _⟩

end CoarseModuliData

/-- **The coarse `j`-line over `ℤ`** (Katz–Mazur 8.2.1): the coarse moduli scheme of `[Γ(1)]` over
`Ell/ℤ` is `Spec ℤ[j]`, with `ℤ[j] = MvPolynomial PUnit (ULift ℤ)`, and the classifying morphism of
an elliptic curve is its `j`-invariant `EllipticCurveGeom.jMap`. -/
theorem ModuliProblem.exists_coarseModuliData_gamma_one :
    ∃ (M : CoarseModuliData (gamma (Spec (.of (ULift.{u} ℤ))) 1))
      (e : M.M ≅ Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))),
      ∀ X α, M.classify X α ≫ e.hom = X.curve.jMap :=
  ⟨.jLine _, AffineSpace.affineLineIntIso, fun X _ ↦ by
    rw [AffineSpace.affineLineIntIso_hom]
    exact X.curve.toJLine_comp_affineLineToInt _⟩

/-- **The coarse `j`-line over any ring** (Katz–Mazur 8.2.1): the coarse moduli scheme of `[Γ(1)]`
over `Ell/R` is the product `Spec ℤ[j] × Spec R`, that is, the affine line over `R`, and the
classifying morphism of an elliptic curve over an `R`-scheme is the pair of its `j`-invariant and
the structure morphism. -/
theorem ModuliProblem.exists_coarseModuliData_gamma_one_of_ring (R : CommRingCat.{u}) :
    ∃ (M : CoarseModuliData (gamma (Spec R) 1))
      (e : M.M ≅ Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) ⨯ Spec R),
      ∀ X α, M.classify X α ≫ e.hom = prod.lift X.curve.jMap X.structureMap :=
  ⟨.jLine (R := R) _, AffineSpace.affineLineIsoProd R,
    fun X _ ↦ X.curve.toJLine_comp_affineLineIsoProd_hom R _⟩

end TauCeti.AlgebraicGeometry
