/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.InnerTwist
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Mixed.Twist

import TauCeti.RingTheory.TensorProduct.MapMul

/-!
# Base change of first-order and mixed restrictions of scalars

Let `k` be a commutative ring, `Λ` a `k`-algebra, `g : R ⟶ S` a morphism of commutative
`k`-algebras and `e` a square-zero element of `R`. Let `P` and `Q` be derivations of `R ⊗[k] Λ` and
`S ⊗[k] Λ` which are intertwined by `g ⊗ id`, for example the scalar extensions of a derivation of
`Λ`. Then base change `M ↦ S ⊗[R] M` along `g` commutes with restriction of scalars along `1 + e P`
over `R` and `1 + g(e) Q` over `S`, by the identity on tensors. The scalar over `S` is given up to
an equality.

The same holds for the mixed restrictions of scalars of two derivations and two parameters. That
comparison is the one for the brackets, through the mixed compositors
`TauCeti.derivationLieAlgebra.mixedRestrictionIso`. Both comparisons are compatible with changes of
the derivations by inner derivations. No flatness is assumed.

The isomorphisms `T_h M ≅ M` of `TauCeti.derivationLieAlgebra.firstOrderTwistIso`, for the twist
`T_h` by an automorphism `1 + f • ad y`, are compatible with base change as well.

## Main definitions

* `CommAlgCat.moduleCatBaseChangeCompFirstOrder`: the comparison for `1 + e P`.
* `CommAlgCat.moduleCatBaseChangeCompMixed`: the comparison for mixed restrictions.

## Main results

* `CommAlgCat.mixedRestrictionIso_trans_moduleCatBaseChangeCompMixed`: compatibility with the mixed
  compositors.
* `CommAlgCat.firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder` and
  `CommAlgCat.mixedRestrictionInnerIso_trans_moduleCatBaseChangeCompMixed`: compatibility with
  changes of the derivations by inner derivations.
* `CommAlgCat.restrictScalarsCongr_trans_moduleCatBaseChangeCompFirstOrder`: compatibility with
  replacing the derivations by equal ones.
* `CommAlgCat.mixedRestrictionIsoOfLieEq_trans_moduleCatBaseChangeCompMixed`: compatibility with the
  comparisons `TauCeti.derivationLieAlgebra.mixedRestrictionIsoOfLieEq` of mixed restriction with
  first-order restriction along `P₀` and `Q₀`, if `⁅P, P'⁆ = P₀ + ad w` and `⁅Q, Q'⁆ = Q₀ + ad w'`.
* `CommAlgCat.isLeftLinear_moduleCatBaseChangeCompFirstOrder_hom`: if a monoid acts compatibly on
  `R ⊗[k] Λ` and `S ⊗[k] Λ`, and `P` and `Q` have compatible inner corrections, then the comparison
  for `1 + e P` is equivariant for the twists of modules.
* `CommAlgCat.isLeftLinear_moduleCatBaseChangeCompMixed_hom`: the same for the comparison of mixed
  restrictions.
* `CommAlgCat.moduleCatBaseChangeLeftLinear_μₗ_comp_firstOrderTwistIso`: the isomorphism
  `T_h (S ⊗[R] M) ≅ S ⊗[R] M` for an infinitesimal inner twist is the base change of the isomorphism
  `T_h M ≅ M`, up to the lineator of base change.
-/

public section

open CategoryTheory TauCeti TauCeti.derivationLieAlgebra
open scoped TensorProduct ModuleCat.Algebra

universe w v u

namespace CommAlgCat

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  {R S : CommAlgCat.{u} k} (g : R ⟶ S)

variable {e f : R} (he : e * e = 0) (hf : f * f = 0) {e' f' : S}
  (hge : g.hom e = e') (hgf : g.hom f = f')
  {P P' : derivationLieAlgebra R (R ⊗[k] Λ)} {Q Q' : derivationLieAlgebra S (S ⊗[k] Λ)}
  (hP : ∀ x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ)
      ((P : Module.End R (R ⊗[k] Λ)) x) =
    (Q : Module.End S (S ⊗[k] Λ)) (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
  (hP' : ∀ x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ)
      ((P' : Module.End R (R ⊗[k] Λ)) x) =
    (Q' : Module.End S (S ⊗[k] Λ)) (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))

/-- Base change commutes with restriction of scalars along first-order automorphisms `1 + e P` over
`R` and `1 + g(e) Q` over `S`, for derivations `P` and `Q` which are intertwined by `g ⊗ id`. -/
noncomputable def moduleCatBaseChangeCompFirstOrder :
    moduleCatBaseChange Λ g ⋙
        ModuleCat.restrictScalars.{u} (firstOrderAlgEquiv e'
          (by rw [← hge, ← map_mul, he, map_zero]) Q).toRingHom ≅
      ModuleCat.restrictScalars.{u} (firstOrderAlgEquiv e he P).toRingHom ⋙
        moduleCatBaseChange Λ g :=
  moduleCatBaseChangeCompRestrictScalars (firstOrderAlgEquiv e he P).commutes
    (firstOrderAlgEquiv e' _ Q).commutes (map_firstOrderAlgEquiv_apply he _
      (fun x ↦ by rw [Algebra.TensorProduct.map_apply_smul, hge]) hP)

/-- The comparison sends `s ⊗ m` to `s ⊗ m`. -/
theorem moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompFirstOrder g he hge hP).hom.app M).hom
        (moduleCatBaseChangeTmul Λ g s m) =
      moduleCatBaseChangeTmul Λ g s
        (N := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he P).toRingHom).obj M) m :=
  -- `moduleCatBaseChangeCompFirstOrder` is a case of `moduleCatBaseChangeCompRestrictScalars`, by
  -- definition.
  moduleCatBaseChangeCompRestrictScalars_hom_app_hom_tmul _ _ _ M s m

/-- The inverse comparison sends `s ⊗ m` to `s ⊗ m`. -/
theorem moduleCatBaseChangeCompFirstOrder_inv_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompFirstOrder g he hge hP).inv.app M).hom
        (moduleCatBaseChangeTmul Λ g s
          (N := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he P).toRingHom).obj M) m) =
      moduleCatBaseChangeTmul Λ g s m :=
  -- `moduleCatBaseChangeCompFirstOrder` is a case of `moduleCatBaseChangeCompRestrictScalars`, by
  -- definition.
  moduleCatBaseChangeCompRestrictScalars_inv_app_hom_tmul _ _ _ M s m

/-- The comparison is compatible with replacing `P` and `Q` by equal derivations, through the
identifications `ModuleCat.restrictScalarsCongr` of the restrictions of scalars. -/
theorem restrictScalarsCongr_trans_moduleCatBaseChangeCompFirstOrder (hPP' : P = P')
    (hQQ' : Q = Q') :
    Functor.isoWhiskerLeft (moduleCatBaseChange Λ g)
        (ModuleCat.restrictScalarsCongr (by rw [hQQ'])) ≪≫
        moduleCatBaseChangeCompFirstOrder g he hge (P := P') (Q := Q')
          (by rwa [← hPP', ← hQQ']) =
      moduleCatBaseChangeCompFirstOrder g he hge hP ≪≫
        Functor.isoWhiskerRight (ModuleCat.restrictScalarsCongr (by rw [hPP']))
          (moduleCatBaseChange Λ g) := by
  subst hPP' hQQ'
  have hrefl {A : Type (max u v)} [Ring A] (σ : A →+* A) :
      ModuleCat.restrictScalarsCongr (f := σ) (g := σ) rfl =
        Iso.refl (ModuleCat.restrictScalars.{u} σ) := by
    ext M x
    exact ModuleCat.restrictScalarsCongr_hom_app rfl M x
  rw [hrefl, hrefl, Functor.isoWhiskerLeft_refl, Functor.isoWhiskerRight_refl, Iso.refl_trans,
    Iso.trans_refl]

/-- The comparison is compatible with changes of the derivations by the inner derivations at `b`
and at its image under `g ⊗ id`. -/
theorem firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder {b : R ⊗[k] Λ}
    {b' : S ⊗[k] Λ} (hb' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) b = b')
    (hb : P' = P + innerDerivation R b) (hQ : Q' = Q + innerDerivation S b') :
    Functor.isoWhiskerLeft (moduleCatBaseChange Λ g)
        (firstOrderRestrictionInnerIso (by rw [← hge, ← map_mul, he, map_zero]) b' hQ) ≪≫
        moduleCatBaseChangeCompFirstOrder g he hge
          (map_apply_of_eq_add_innerDerivation hP hb' hb hQ) =
      moduleCatBaseChangeCompFirstOrder g he hge hP ≪≫
        Functor.isoWhiskerRight (firstOrderRestrictionInnerIso he b hb)
          (moduleCatBaseChange Λ g) := by
  have hP' := map_apply_of_eq_add_innerDerivation hP hb' hb hQ
  ext M : 3
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  induction x using moduleCatBaseChange_obj_inductionOn with
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ _ hx hy).trans (map_add _ x y).symm)
  | tmul s m =>
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      ModuleCat.hom_comp]
    have hu : (1 + e' • b' : S ⊗[k] Λ) =
        Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (1 + e • b) := by
      rw [map_add, map_one, Algebra.TensorProduct.map_apply_smul, hge, hb']
    -- Both composites send `s ⊗ m` to `s ⊗ (1 + e • b) • m`.
    have h₁ := (firstOrderRestrictionInnerIso_hom_app_apply
      (by rw [← hge, ← map_mul, he, map_zero]) b' hQ
      ((moduleCatBaseChange Λ g).obj M) (moduleCatBaseChangeTmul Λ g s m)).trans <|
        (congrArg (· • moduleCatBaseChangeTmul Λ g s m) hu).trans
          (tensorProductMap_smul_moduleCatBaseChangeTmul Λ g (1 + e • b) s m)
    have h₂ := moduleCatBaseChange_map_hom_tmul Λ g
      ((firstOrderRestrictionInnerIso he b hb).hom.app M) s m
    let α := (moduleCatBaseChangeCompFirstOrder g he hge hP').hom.app M
    let β := (moduleCatBaseChange Λ g).map ((firstOrderRestrictionInnerIso he b hb).hom.app M)
    -- The goal compares two composites of linear maps, applied to `s ⊗ m`. `LinearMap.comp_apply`
    -- does not rewrite them, since the types of the factors agree only up to unfolding the
    -- functors. So the factors are evaluated one after the other by definition.
    exact ((congrArg α.hom h₁).trans
      (moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he hge hP' M s _)).trans
      ((congrArg β.hom
        (moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he hge hP M s m)).trans
      (h₂.trans (congrArg (moduleCatBaseChangeTmul Λ g s)
        (firstOrderRestrictionInnerIso_hom_app_apply he b hb M m)))).symm

/-- Base change commutes with the mixed restriction of scalars. The comparison is that for
the bracket, through the mixed compositors. -/
noncomputable def moduleCatBaseChangeCompMixed :
    moduleCatBaseChange Λ g ⋙ mixedRestriction.{u} (e := e') (f := f')
        (by rw [← hge, ← map_mul, he, map_zero]) (by rw [← hgf, ← map_mul, hf, map_zero]) Q Q' ≅
      mixedRestriction.{u} he hf P P' ⋙ moduleCatBaseChange Λ g :=
  Functor.isoWhiskerLeft _ (mixedRestrictionIso _ _ Q Q').symm ≪≫
    moduleCatBaseChangeCompFirstOrder g (by rw [mul_mul_mul_comm, he, zero_mul])
      (by rw [map_mul, hge, hgf]) (map_lie_apply hP hP') ≪≫
    Functor.isoWhiskerRight (mixedRestrictionIso he hf P P') _

/-- **The comparison for mixed restrictions is compatible with the mixed compositors**: under them,
it is the comparison for the restrictions along the brackets, with parameters `e * f` and
`e' * f'`. -/
theorem mixedRestrictionIso_trans_moduleCatBaseChangeCompMixed :
    Functor.isoWhiskerLeft (moduleCatBaseChange Λ g)
        (mixedRestrictionIso (e := e') (f := f') (by rw [← hge, ← map_mul, he, map_zero])
          (by rw [← hgf, ← map_mul, hf, map_zero]) Q Q') ≪≫
        moduleCatBaseChangeCompMixed g he hf hge hgf hP hP' =
      moduleCatBaseChangeCompFirstOrder g (by rw [mul_mul_mul_comm, he, zero_mul])
          (by rw [map_mul, hge, hgf]) (map_lie_apply hP hP') ≪≫
        Functor.isoWhiskerRight (mixedRestrictionIso he hf P P') (moduleCatBaseChange Λ g) := by
  rw [moduleCatBaseChangeCompMixed, ← Functor.isoWhiskerLeft_symm, Iso.self_symm_id_assoc]

/-- The comparison for mixed restrictions sends `s ⊗ m` to `s ⊗ m`. -/
theorem moduleCatBaseChangeCompMixed_hom_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompMixed g he hf hge hgf hP hP').hom.app M).hom
        (moduleCatBaseChangeTmul Λ g s m) =
      moduleCatBaseChangeTmul Λ g s (N := (mixedRestriction he hf P P').obj M) m := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
  simp only [moduleCatBaseChangeCompMixed, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, ModuleCat.hom_comp]
  -- The two compositors are identities on elements, and the middle comparison is one on tensors.
  have h₁ := mixedRestrictionIso_inv_app_apply he' hf' Q Q' ((moduleCatBaseChange Λ g).obj M)
    (moduleCatBaseChangeTmul Λ g s m)
  have h₂ := moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g
    (by rw [mul_mul_mul_comm, he, zero_mul])
    (show g.hom (e * f) = e' * f' by rw [map_mul, hge, hgf]) (map_lie_apply hP hP') M s m
  have h₃ := moduleCatBaseChange_map_hom_tmul Λ g ((mixedRestrictionIso he hf P P').hom.app M) s m
  let α := (moduleCatBaseChangeCompFirstOrder g
    (by rw [mul_mul_mul_comm, he, zero_mul])
    (show g.hom (e * f) = e' * f' by rw [map_mul, hge, hgf]) (map_lie_apply hP hP')).hom.app M
  let β := (moduleCatBaseChange Λ g).map ((mixedRestrictionIso he hf P P').hom.app M)
  -- The goal is about a composite of linear maps, applied to `s ⊗ m`. `LinearMap.comp_apply` does
  -- not rewrite it, since the types of the factors agree only up to unfolding the functors. So the
  -- factors are evaluated one after the other by definition.
  exact (congrArg (fun x => β.hom (α.hom x)) h₁).trans <| (congrArg β.hom h₂).trans <|
    h₃.trans (congrArg (moduleCatBaseChangeTmul Λ g s)
      (mixedRestrictionIso_hom_app_apply he hf P P' M m))

/-- The inverse comparison for mixed restrictions sends `s ⊗ m` to `s ⊗ m`. -/
theorem moduleCatBaseChangeCompMixed_inv_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompMixed g he hf hge hgf hP hP').inv.app M).hom
        (moduleCatBaseChangeTmul Λ g s (N := (mixedRestriction he hf P P').obj M) m) =
      moduleCatBaseChangeTmul Λ g s m := by
  rw [← moduleCatBaseChangeCompMixed_hom_app_hom_tmul g he hf hge hgf hP hP' M s m]
  -- The maps of `α.app M` are the components of `α` at `M`, by `Iso.app_hom` and `Iso.app_inv`.
  exact ((moduleCatBaseChangeCompMixed g he hf hge hgf hP hP').app M).hom_inv_id_apply _

/-- The comparison for mixed restrictions is compatible with changes of both derivations by the
inner derivations at `b`, `c` and at their images under `g ⊗ id`. -/
theorem mixedRestrictionInnerIso_trans_moduleCatBaseChangeCompMixed
    {P₁ P₁' : derivationLieAlgebra R (R ⊗[k] Λ)} {Q₁ Q₁' : derivationLieAlgebra S (S ⊗[k] Λ)}
    {b c : R ⊗[k] Λ} {b' c' : S ⊗[k] Λ}
    (hb' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) b = b')
    (hc' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) c = c')
    (hb : P₁ = P + innerDerivation R b) (hc : P₁' = P' + innerDerivation R c)
    (hbQ : Q₁ = Q + innerDerivation S b') (hcQ : Q₁' = Q' + innerDerivation S c') :
    Functor.isoWhiskerLeft (moduleCatBaseChange Λ g)
        (mixedRestrictionInnerIso (by rw [← hge, ← map_mul, he, map_zero])
          (by rw [← hgf, ← map_mul, hf, map_zero]) b' c' hbQ hcQ) ≪≫
        moduleCatBaseChangeCompMixed g he hf hge hgf
          (map_apply_of_eq_add_innerDerivation hP hb' hb hbQ)
          (map_apply_of_eq_add_innerDerivation hP' hc' hc hcQ) =
      moduleCatBaseChangeCompMixed g he hf hge hgf hP hP' ≪≫
        Functor.isoWhiskerRight (mixedRestrictionInnerIso he hf b c hb hc)
          (moduleCatBaseChange Λ g) := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
  -- By definition of `mixedRestrictionInnerIso`, this is the square for the brackets, whose
  -- witness is `P c - P' b + ⁅b, c⁆`, up to the compositors, which cancel.
  have hF := firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder g
    (by rw [mul_mul_mul_comm, he, zero_mul])
    (show g.hom (e * f) = e' * f' by rw [map_mul, hge, hgf]) (map_lie_apply hP hP')
    (P' := ⁅P₁, P₁'⁆) (Q' := ⁅Q₁, Q₁'⁆)
    (b := P.val c - P'.val b + (b * c - c * b)) (b' := Q.val c' - Q'.val b' + (b' * c' - c' * b'))
    (by simp only [map_add, map_sub, map_mul, hP, hP', hb', hc'])
    (by rw [hb, hc, add_innerDerivation_lie_add_innerDerivation, Ring.lie_def])
    (by rw [hbQ, hcQ, add_innerDerivation_lie_add_innerDerivation, Ring.lie_def])
  have hQ := mixedRestrictionIso_trans_mixedRestrictionInnerIso he' hf' b' c' hbQ hcQ
  have hP₁ := mixedRestrictionIso_trans_mixedRestrictionInnerIso he hf b c hb hc
  simp only [Ring.lie_def b c] at hP₁
  simp only [Ring.lie_def b' c'] at hQ
  have cancel {X Y Z : ModuleCat.{u} (R ⊗[k] Λ) ⥤ ModuleCat.{u} (S ⊗[k] Λ)} (i : X ≅ Y)
      {j₁ j₂ : Y ≅ Z} (h : i ≪≫ j₁ = i ≪≫ j₂) : j₁ = j₂ := by
    rw [← Iso.symm_self_id_assoc i j₁, h, Iso.symm_self_id_assoc]
  -- It suffices to compare the composites with the compositor over `S`. Move the compositors past
  -- the two sides, and use the square `hF` for the brackets in the middle.
  refine cancel (Functor.isoWhiskerLeft _ (mixedRestrictionIso he' hf' Q Q')) ?_
  rw [← Iso.trans_assoc, ← Functor.isoWhiskerLeft_trans, hQ, Functor.isoWhiskerLeft_trans,
    Iso.trans_assoc, mixedRestrictionIso_trans_moduleCatBaseChangeCompMixed, ← Iso.trans_assoc, hF,
    Iso.trans_assoc, ← Functor.isoWhiskerRight_trans, ← hP₁, Functor.isoWhiskerRight_trans,
    ← Iso.trans_assoc, ← mixedRestrictionIso_trans_moduleCatBaseChangeCompMixed, Iso.trans_assoc]

/-- The comparison for mixed restrictions is compatible with the comparisons for brackets known up
to inner derivations: if `⁅P, P'⁆ = P₀ + ad w` and `⁅Q, Q'⁆ = Q₀ + ad w'`, where `w'` is the image
of `w` under `g ⊗ id`, it corresponds to the comparison for restriction along `P₀` and `Q₀`, with
parameters `e * f` and `e' * f'`. -/
theorem mixedRestrictionIsoOfLieEq_trans_moduleCatBaseChangeCompMixed
    {P₀ : derivationLieAlgebra R (R ⊗[k] Λ)} {Q₀ : derivationLieAlgebra S (S ⊗[k] Λ)}
    (hP₀ : ∀ x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (P₀.val x) =
      Q₀.val (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
    {w : R ⊗[k] Λ} {w' : S ⊗[k] Λ} (hw' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) w = w')
    (hw : ⁅P, P'⁆ = P₀ + innerDerivation R w) (hwQ : ⁅Q, Q'⁆ = Q₀ + innerDerivation S w') :
    Functor.isoWhiskerLeft (moduleCatBaseChange Λ g)
        (mixedRestrictionIsoOfLieEq (e := e') (f := f') (by rw [← hge, ← map_mul, he, map_zero])
          (by rw [← hgf, ← map_mul, hf, map_zero]) w' hwQ) ≪≫
        moduleCatBaseChangeCompMixed g he hf hge hgf hP hP' =
      moduleCatBaseChangeCompFirstOrder g (by rw [mul_mul_mul_comm, he, zero_mul])
          (by rw [map_mul, hge, hgf]) hP₀ ≪≫
        Functor.isoWhiskerRight (mixedRestrictionIsoOfLieEq he hf w hw)
          (moduleCatBaseChange Λ g) := by
  rw [mixedRestrictionIsoOfLieEq_def, mixedRestrictionIsoOfLieEq_def, Functor.isoWhiskerLeft_trans,
    Iso.trans_assoc, mixedRestrictionIso_trans_moduleCatBaseChangeCompMixed, ← Iso.trans_assoc,
    firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder (hP := hP₀) (hb' := hw'),
    Iso.trans_assoc, ← Functor.isoWhiskerRight_trans]

section Twist

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable {H : Type*} [Monoid H]
  {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hg : ∀ h x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
  {b : H → R ⊗[k] Λ} {b' : H → S ⊗[k] Λ} (hb : IsInnerCorrection aR P b)
  (hb' : IsInnerCorrection aS Q b')

include hge hg in
/-- The units `1 - e (a h)⁻¹ (b h)` which define the lineators over `R` go to those over `S`. -/
private lemma map_one_sub_smul_symm (h : H) {y : R ⊗[k] Λ} {y' : S ⊗[k] Λ}
    (hy : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) y = y') :
    Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (1 - e • (aR h).symm y) =
      1 - e' • (aS h).symm y' := by
  have hs : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) ((aR h).symm y) =
      (aS h).symm y' := by
    rw [RingEquiv.eq_symm_apply, ← hg, RingEquiv.apply_symm_apply, hy]
  rw [map_sub, map_one, Algebra.TensorProduct.map_apply_smul, hge, hs]

/-- **The base-change comparison of first-order restrictions is equivariant.** Let a monoid `H` act
on `R ⊗[k] Λ` and `S ⊗[k] Λ` compatibly with `g`, and let the inner corrections `b` of `P` and `b'`
of `Q` be compatible with `g`. Then the comparison is compatible with the equivariant structures on
base change and on the restrictions of scalars. -/
theorem isLeftLinear_moduleCatBaseChangeCompFirstOrder_hom
    (hbb' : ∀ h, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (b h) = b' h) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hg
    letI := leftLinearRestrictScalarsFirstOrder.{u} he hR hb
    letI := leftLinearRestrictScalarsFirstOrder.{u}
      (show e' * e' = 0 by rw [← hge, ← map_mul, he, map_zero]) hS hb'
    NatTrans.IsLeftLinear (moduleCatBaseChangeCompFirstOrder g he hge hP).hom (Discrete H) := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := moduleCatBaseChangeLeftLinear hR hS hg
  let := leftLinearRestrictScalarsFirstOrder.{u} he hR hb
  let := leftLinearRestrictScalarsFirstOrder.{u} he' hS hb'
  refine ⟨fun c M ↦ ?_⟩
  rw [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxLeftLinear.comp_μₗ]
  refine twist_restrictScalars_moduleCatBaseChange_hom_ext c fun s m ↦ ?_
  set r : R ⊗[k] Λ := 1 - e • (aR c.as).symm (b c.as)
  -- Both composites send `s ⊗ m` to `s ⊗ r m`. They are evaluated one factor at a time, and the
  -- lemmas are applied as terms, since `rw` does not identify the underlying types of a module and
  -- of its restriction of scalars.
  have h₁ := (leftLinearRestrictScalarsFirstOrder_μₗ_twistElem he' hS hb' c
    ((moduleCatBaseChange Λ g).obj M) (moduleCatBaseChangeTmul Λ g s m)).trans <|
      congrArg (aS.twistElem c) <| (congrArg (· • moduleCatBaseChangeTmul Λ g s m)
        (map_one_sub_smul_symm g hge hg c.as (hbb' c.as)).symm).trans
          (tensorProductMap_smul_moduleCatBaseChangeTmul Λ g r s m)
  have h₂ := moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem hR hS hg c M s (r • m)
  have h₃ := moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he hge hP (c ⊙ₗ M) s
    (aR.twistElem c (r • m))
  have h₄ := congrArg (aS.twistElem c)
    (moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he hge hP M s m)
  have h₅ := moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem hR hS hg c
    ((ModuleCat.restrictScalars (firstOrderAlgEquiv e he P).toRingHom).obj M) s m
  have h₆ := (moduleCatBaseChange_map_hom_tmul Λ g (μₗ (ModuleCat.restrictScalars.{u}
    (firstOrderAlgEquiv e he P).toRingHom) c M) s (aR.twistElem c
      (X := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he P).toRingHom).obj M) m)).trans <|
    congrArg _ (leftLinearRestrictScalarsFirstOrder_μₗ_twistElem he hR hb c M m)
  refine .trans (congrArg ((moduleCatBaseChangeCompFirstOrder g he hge hP).hom.app (c ⊙ₗ M)).hom
    ((congrArg (μₗ (moduleCatBaseChange Λ g) c M).hom h₁).trans h₂)) (h₃.trans (.symm ?_))
  exact (congrArg ((moduleCatBaseChange Λ g).map (μₗ (ModuleCat.restrictScalars.{u}
    (firstOrderAlgEquiv e he P).toRingHom) c M)).hom
      ((congrArg (μₗ (moduleCatBaseChange Λ g) c _).hom h₄).trans h₅)).trans h₆

/-- **The base-change comparison of mixed restrictions is equivariant.** Let a monoid `H` act on
`R ⊗[k] Λ` and `S ⊗[k] Λ` compatibly with `g`, and let the inner corrections `b` of `P` and `c` of
`P'` over `R`, and `b'` of `Q` and `c'` of `Q'` over `S`, be compatible with `g`. Then the
comparison is compatible with the equivariant structures on base change and on the mixed
restrictions. -/
theorem isLeftLinear_moduleCatBaseChangeCompMixed_hom {c : H → R ⊗[k] Λ} {c' : H → S ⊗[k] Λ}
    (hc : IsInnerCorrection aR P' c) (hc' : IsInnerCorrection aS Q' c')
    (hbb' : ∀ h, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (b h) = b' h)
    (hcc' : ∀ h, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (c h) = c' h) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hg
    letI := leftLinearMixedRestriction.{u} he hf hR hb hc
    letI := leftLinearMixedRestriction.{u} (e := e') (f := f')
      (by rw [← hge, ← map_mul, he, map_zero]) (by rw [← hgf, ← map_mul, hf, map_zero]) hS hb' hc'
    NatTrans.IsLeftLinear (moduleCatBaseChangeCompMixed g he hf hge hgf hP hP').hom
      (Discrete H) := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
  have hef : e * f * (e * f) = 0 := by rw [mul_mul_mul_comm, he, zero_mul]
  have hef' : e' * f' * (e' * f') = 0 := by rw [mul_mul_mul_comm, he', zero_mul]
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := moduleCatBaseChangeLeftLinear hR hS hg
  let := leftLinearMixedRestriction.{u} he hf hR hb hc
  let := leftLinearMixedRestriction.{u} he' hf' hS hb' hc'
  let := leftLinearRestrictScalarsFirstOrder.{u} hef hR (hb.lie hc)
  let := leftLinearRestrictScalarsFirstOrder.{u} hef' hS (hb'.lie hc')
  have := isLeftLinear_mixedRestrictionIso_hom.{u} he hf hR hb hc
  have := isLeftLinear_mixedRestrictionIso_hom.{u} he' hf' hS hb' hc'
  have := isLeftLinear_moduleCatBaseChangeCompFirstOrder_hom g hef
    (show g.hom (e * f) = e' * f' by rw [map_mul, hge, hgf]) (map_lie_apply hP hP') hR hS hg
    (hb.lie hc) (hb'.lie hc') fun h ↦ by
      simp only [Ring.lie_def, map_add, map_sub, map_mul, hP, hP', hbb', hcc']
  rw [moduleCatBaseChangeCompMixed, Iso.trans_hom, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

variable {g} in
include hgf in
/-- **Infinitesimal inner twists are compatible with base change.** Let `c` act on `R ⊗[k] Λ` by
`1 + f • ad y` and on `S ⊗[k] Λ` by `1 + f' • ad y'`, where `f'` and `y'` are the images of `f` and
`y`. The isomorphism `T_c (S ⊗[R] M) ≅ S ⊗[R] M` is the composite of the lineator
`T_c (S ⊗[R] M) ⟶ S ⊗[R] T_c M` with the base change of the isomorphism `T_c M ≅ M`. -/
theorem moduleCatBaseChangeLeftLinear_μₗ_comp_firstOrderTwistIso (hf' : f' * f' = 0)
    {c : Discrete H} {y : R ⊗[k] Λ} {y' : S ⊗[k] Λ}
    (hy : ∀ x, aR c.as x = firstOrderAlgEquiv f hf (innerDerivation R y) x)
    (hy' : ∀ x, aS c.as x = firstOrderAlgEquiv f' hf' (innerDerivation S y') x)
    (hyy' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) y = y')
    (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hg
    μₗ (moduleCatBaseChange Λ g) c M ≫
        (moduleCatBaseChange Λ g).map ((firstOrderTwistIso hf aR c y hy).hom.app M) =
      (firstOrderTwistIso hf' aS c y' hy').hom.app ((moduleCatBaseChange Λ g).obj M) := by
  rw [firstOrderTwistIso_def, firstOrderTwistIso_def]
  exact moduleCatBaseChangeLeftLinear_μₗ_comp_twistIsoOfUnit hR hS hg _ _ (by
    rw [val_oneAddSmulUnit, val_oneAddSmulUnit, map_add, map_one,
      Algebra.TensorProduct.map_apply_smul, hgf, hyy']) M

end Twist

end CommAlgCat
