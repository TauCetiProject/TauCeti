/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist.Basic
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Mixed

/-!
# Base change of first-order and mixed transport

Let `Λ` be a topological algebra over a commutative ring `k`, let `g : R ⟶ S` be a morphism of
commutative `k`-algebras, and let `e` be a square-zero element of `R`. For a continuous derivation
`D` of `Λ` and a character `χ : Z → R` of the center, base change `M ↦ S ⊗[R] M` along `g` commutes
with transport of strict character fibers along `D`, with parameter `e` over `R` and `g e` over `S`:

```text
C_R(χ) ----------> C_R(χ + e (χ ∘ D))
  |                        |
C_S(g ∘ χ) ------> C_S(g ∘ χ + g(e) (g ∘ χ ∘ D))
```

The isomorphism in this square is the identity on tensors. The same holds for the mixed
second-order transport of two derivations and two parameters. Both squares are compatible with the
comparisons for derivations which differ by inner derivations. No flatness is assumed.

The squares are those of restriction of scalars for all modules, restricted to the character fibers.
For all modules, the derivations need not come from `Λ`: it is enough that derivations `P` of
`R ⊗[k] Λ` and `Q` of `S ⊗[k] Λ` are intertwined by `g ⊗ id`. The square for the mixed restriction
is that for the bracket, through the mixed compositors
`TauCeti.derivationLieAlgebra.mixedRestrictionIso`.

The scalars and the characters over `S` are given up to equalities, so that the squares can be
pasted.

## Main definitions

* `CommAlgCat.moduleCatBaseChangeCompFirstOrder` and `CommAlgCat.moduleCatBaseChangeCompMixed`: the
  squares for restriction of scalars of all modules.
* `CommAlgCat.firstOrderTransportBaseChange`: the square for first-order transport.
* `CommAlgCat.mixedTransportBaseChange`: the square for mixed transport.

## Main results

* `CommAlgCat.firstOrderTransportInnerIso_trans_firstOrderTransportBaseChange` and
  `CommAlgCat.mixedTransportInnerIso_trans_mixedTransportBaseChange`: compatibility with changes of
  the derivations by inner derivations.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base,
  and their base change.
-/

public section

open CategoryTheory TauCeti TauCeti.derivationLieAlgebra
open scoped TensorProduct ModuleCat.Algebra

universe w v u

namespace CommAlgCat

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  {R S : CommAlgCat.{u} k} (g : R ⟶ S)

section ModuleCat

/-! ### All modules -/

variable {e f : R} (he : e * e = 0) (hf : f * f = 0) {e' f' : S} (he' : e' * e' = 0)
  (hf' : f' * f' = 0) (hge : g.hom e = e') (hgf : g.hom f = f')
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
        ModuleCat.restrictScalars.{u} (firstOrderAlgEquiv e' he' Q).toRingHom ≅
      ModuleCat.restrictScalars.{u} (firstOrderAlgEquiv e he P).toRingHom ⋙
        moduleCatBaseChange Λ g :=
  moduleCatBaseChangeCompRestrictScalars (firstOrderAlgEquiv e he P).commutes
    (firstOrderAlgEquiv e' he' Q).commutes (map_firstOrderAlgEquiv_apply hP he he' hge)

/-- The comparison sends `s ⊗ m` to `s ⊗ m`. -/
theorem moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompFirstOrder g he he' hge hP).hom.app M).hom
        (moduleCatBaseChangeTmul Λ g s m) =
      moduleCatBaseChangeTmul Λ g s
        (N := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he P).toRingHom).obj M) m :=
  moduleCatBaseChangeCompRestrictScalars_hom_app_hom_tmul _ _ _ M s m

/-- The inverse comparison sends `s ⊗ m` to `s ⊗ m`. -/
theorem moduleCatBaseChangeCompFirstOrder_inv_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompFirstOrder g he he' hge hP).inv.app M).hom
        (moduleCatBaseChangeTmul Λ g s
          (N := (ModuleCat.restrictScalars (firstOrderAlgEquiv e he P).toRingHom).obj M) m) =
      moduleCatBaseChangeTmul Λ g s m :=
  moduleCatBaseChangeCompRestrictScalars_inv_app_hom_tmul _ _ _ M s m

/-- The comparison is compatible with changes of the derivations by the inner derivations at `b`
and at its image under `g ⊗ id`. -/
theorem firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder {b : R ⊗[k] Λ}
    {b' : S ⊗[k] Λ} (hb' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) b = b')
    (hb : P' = P + innerDerivation R b) (hQ : Q' = Q + innerDerivation S b') :
    Functor.isoWhiskerLeft (moduleCatBaseChange Λ g) (firstOrderRestrictionInnerIso he' b' hQ) ≪≫
        moduleCatBaseChangeCompFirstOrder g he he' hge hP' =
      moduleCatBaseChangeCompFirstOrder g he he' hge hP ≪≫
        Functor.isoWhiskerRight (firstOrderRestrictionInnerIso he b hb)
          (moduleCatBaseChange Λ g) := by
  ext M : 3
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  induction x using moduleCatBaseChange_obj_inductionOn with
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ _ hx hy).trans (map_add _ x y).symm)
  | tmul s m =>
    have hu : (1 + e' • b' : S ⊗[k] Λ) =
        Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (1 + e • b) := by
      rw [map_add, map_one, Algebra.smul_def, Algebra.smul_def, map_mul, hb', ← hge]
      simp [Algebra.TensorProduct.algebraMap_apply]
    -- Both composites send `s ⊗ m` to `s ⊗ (1 + e • b) • m`.
    have h₁ := (firstOrderRestrictionInnerIso_hom_app_apply he' b' hQ
      ((moduleCatBaseChange Λ g).obj M) (moduleCatBaseChangeTmul Λ g s m)).trans <|
        (congrArg (· • moduleCatBaseChangeTmul Λ g s m) hu).trans
          (tensorProductMap_smul_moduleCatBaseChangeTmul Λ g (1 + e • b) s m)
    have h₂ := moduleCatBaseChange_map_hom_tmul Λ g
      ((firstOrderRestrictionInnerIso he b hb).hom.app M) s m
    let α := (moduleCatBaseChangeCompFirstOrder g he he' hge hP').hom.app M
    let β := (moduleCatBaseChange Λ g).map ((firstOrderRestrictionInnerIso he b hb).hom.app M)
    exact ((congrArg α.hom h₁).trans
      (moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he he' hge hP' M s _)).trans
      ((congrArg β.hom
        (moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he he' hge hP M s m)).trans
      (h₂.trans (congrArg (moduleCatBaseChangeTmul Λ g s)
        (firstOrderRestrictionInnerIso_hom_app_apply he b hb M m)))).symm

include hP hP' in
/-- If `g ⊗ id` intertwines two pairs of derivations, it intertwines their brackets. -/
private theorem map_lie_apply (x : R ⊗[k] Λ) :
    Algebra.TensorProduct.map g.hom (AlgHom.id k Λ)
        (((⁅P, P'⁆ : derivationLieAlgebra R (R ⊗[k] Λ)) : Module.End R (R ⊗[k] Λ)) x) =
      ((⁅Q, Q'⁆ : derivationLieAlgebra S (S ⊗[k] Λ)) : Module.End S (S ⊗[k] Λ))
        (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x) := by
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    map_sub, hP, hP']

/-- Base change commutes with the mixed restriction of scalars. The comparison is that for
the bracket, through the mixed compositors. -/
noncomputable def moduleCatBaseChangeCompMixed :
    moduleCatBaseChange Λ g ⋙ mixedRestriction.{u} he' hf' Q Q' ≅
      mixedRestriction.{u} he hf P P' ⋙ moduleCatBaseChange Λ g :=
  Functor.isoWhiskerLeft _ (mixedRestrictionIso he' hf' Q Q').symm ≪≫
    moduleCatBaseChangeCompFirstOrder g _ _ (by rw [map_mul, hge, hgf])
      (map_lie_apply g hP hP') ≪≫
    Functor.isoWhiskerRight (mixedRestrictionIso he hf P P') _

/-- The comparison for mixed restrictions sends `s ⊗ m` to `s ⊗ m`. -/
theorem moduleCatBaseChangeCompMixed_hom_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompMixed g he hf he' hf' hge hgf hP hP').hom.app M).hom
        (moduleCatBaseChangeTmul Λ g s m) =
      moduleCatBaseChangeTmul Λ g s (N := (mixedRestriction he hf P P').obj M) m := by
  -- The two compositors are identities on elements, and the middle comparison is one on tensors.
  have h₁ := mixedRestrictionIso_inv_app_apply he' hf' Q Q' ((moduleCatBaseChange Λ g).obj M)
    (moduleCatBaseChangeTmul Λ g s m)
  have h₂ := moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g
    (by rw [mul_mul_mul_comm, he, zero_mul]) (by rw [mul_mul_mul_comm, he', zero_mul])
    (show g.hom (e * f) = e' * f' by rw [map_mul, hge, hgf]) (map_lie_apply g hP hP') M s m
  have h₃ := moduleCatBaseChange_map_hom_tmul Λ g ((mixedRestrictionIso he hf P P').hom.app M) s m
  let α := (moduleCatBaseChangeCompFirstOrder g
    (by rw [mul_mul_mul_comm, he, zero_mul]) (by rw [mul_mul_mul_comm, he', zero_mul])
    (show g.hom (e * f) = e' * f' by rw [map_mul, hge, hgf]) (map_lie_apply g hP hP')).hom.app M
  let β := (moduleCatBaseChange Λ g).map ((mixedRestrictionIso he hf P P').hom.app M)
  exact (congrArg (fun x => β.hom (α.hom x)) h₁).trans <| (congrArg β.hom h₂).trans <|
    h₃.trans (congrArg (moduleCatBaseChangeTmul Λ g s)
      (mixedRestrictionIso_hom_app_apply he hf P P' M m))

/-- The comparison for mixed restrictions is compatible with changes of both derivations by the
inner derivations at `b`, `c` and at their images under `g ⊗ id`. -/
theorem mixedRestrictionInnerIso_trans_moduleCatBaseChangeCompMixed
    {P₁ P₁' : derivationLieAlgebra R (R ⊗[k] Λ)} {Q₁ Q₁' : derivationLieAlgebra S (S ⊗[k] Λ)}
    (hP₁ : ∀ x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ)
        ((P₁ : Module.End R (R ⊗[k] Λ)) x) =
      (Q₁ : Module.End S (S ⊗[k] Λ)) (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
    (hP₁' : ∀ x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ)
        ((P₁' : Module.End R (R ⊗[k] Λ)) x) =
      (Q₁' : Module.End S (S ⊗[k] Λ)) (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
    {b c : R ⊗[k] Λ} {b' c' : S ⊗[k] Λ}
    (hb' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) b = b')
    (hc' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) c = c')
    (hb : P₁ = P + innerDerivation R b) (hc : P₁' = P' + innerDerivation R c)
    (hbQ : Q₁ = Q + innerDerivation S b') (hcQ : Q₁' = Q' + innerDerivation S c') :
    Functor.isoWhiskerLeft (moduleCatBaseChange Λ g)
        (mixedRestrictionInnerIso he' hf' b' c' hbQ hcQ) ≪≫
        moduleCatBaseChangeCompMixed g he hf he' hf' hge hgf hP₁ hP₁' =
      moduleCatBaseChangeCompMixed g he hf he' hf' hge hgf hP hP' ≪≫
        Functor.isoWhiskerRight (mixedRestrictionInnerIso he hf b c hb hc)
          (moduleCatBaseChange Λ g) := by
  -- By definition of `mixedRestrictionInnerIso`, this is the square for the brackets, whose
  -- witness is `P c - P' b + ⁅b, c⁆`, up to the compositors, which cancel.
  have hF := firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder g
    (by rw [mul_mul_mul_comm, he, zero_mul]) (by rw [mul_mul_mul_comm, he', zero_mul])
    (show g.hom (e * f) = e' * f' by rw [map_mul, hge, hgf]) (map_lie_apply g hP hP')
    (map_lie_apply g hP₁ hP₁')
    (b := P.val c - P'.val b + (b * c - c * b)) (b' := Q.val c' - Q'.val b' + (b' * c' - c' * b'))
    (by simp only [map_add, map_sub, map_mul, hP, hP', hb', hc'])
    (by rw [hb, hc, add_innerDerivation_lie_add_innerDerivation, Ring.lie_def])
    (by rw [hbQ, hcQ, add_innerDerivation_lie_add_innerDerivation, Ring.lie_def])
  rw [← Iso.symm_self_id_assoc (mixedRestrictionIso he' hf' Q Q')
      (mixedRestrictionInnerIso he' hf' b' c' hbQ hcQ),
    mixedRestrictionIso_trans_mixedRestrictionInnerIso,
    ← Iso.symm_self_id_assoc (mixedRestrictionIso he hf P P')
      (mixedRestrictionInnerIso he hf b c hb hc),
    mixedRestrictionIso_trans_mixedRestrictionInnerIso]
  simp only [Ring.lie_def b c, Ring.lie_def b' c']
  simp only [moduleCatBaseChangeCompMixed, Functor.isoWhiskerLeft_trans,
    Functor.isoWhiskerRight_trans, ← Functor.isoWhiskerLeft_symm, ← Functor.isoWhiskerRight_symm,
    Iso.trans_assoc, Iso.self_symm_id_assoc]
  congr 1
  simpa only [Iso.trans_assoc] using congrArg (· ≪≫ Functor.isoWhiskerRight
    (mixedRestrictionIso he hf P₁ P₁') (moduleCatBaseChange Λ g)) hF

end ModuleCat

section Fiber

/-! ### Strict character fibers -/

variable [TopologicalSpace Λ] {e f : R} (he : e * e = 0) (hf : f * f = 0) {e' f' : S}
  (hge : g.hom e = e') (hgf : g.hom f = f') {D E D' E' : derivationLieAlgebra k Λ}
  (hD : Continuous (D : Module.End k Λ)) (hE : Continuous (E : Module.End k Λ))
  (hD' : Continuous (D' : Module.End k Λ)) (hE' : Continuous (E' : Module.End k Λ))
  {χ χ' : Subalgebra.center k Λ →ₐ[k] R} {ψ ψ' : Subalgebra.center k Λ →ₐ[k] S}

-- The lemmas below on components are not simp lemmas: `simp` first rewrites the objects in the
-- types of their left-hand sides, by the lemmas on the objects of the functors.

section FirstOrder

variable (h : firstOrderCharacter e he D χ = χ') (hχ : g.hom.comp χ = ψ) (hχ' : g.hom.comp χ' = ψ')

/-- **First-order transport commutes with base change** along `g`, where the parameter `e` over `R`
becomes `e' = g e` over `S`. The comparison is the identity on tensors. -/
noncomputable def firstOrderTransportBaseChange :
    relativeDiscreteCentralCharacterBaseChange g hχ ⋙
        (firstOrderTransport.{u} e' _ hD
          (firstOrderCharacter_eq_of_comp_eq e he D hge h hχ hχ')).functor ≅
      (firstOrderTransport.{u} e he hD h).functor ⋙
        relativeDiscreteCentralCharacterBaseChange g hχ' :=
  ((relativeDiscreteCentralCharacterModules ψ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (moduleCatBaseChangeCompFirstOrder g he (by rw [← hge, ← map_mul, he, map_zero]) hge
        (map_baseChange_apply g.hom D)))

/-- The base-change comparison of first-order transport is the identity on tensors. -/
theorem firstOrderTransportBaseChange_hom_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((firstOrderTransportBaseChange g he hge hD h hχ hχ').hom.app M).hom.hom
        (moduleCatBaseChangeTmul Λ g s m) =
      moduleCatBaseChangeTmul Λ g s
        (N := ((firstOrderTransport.{u} e he hD h).functor.obj M).obj) m :=
  moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he
    (by rw [← hge, ← map_mul, he, map_zero]) hge (map_baseChange_apply g.hom D) M.obj s m

/-- The inverse base-change comparison of first-order transport is the identity on tensors. -/
theorem firstOrderTransportBaseChange_inv_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((firstOrderTransportBaseChange g he hge hD h hχ hχ').inv.app M).hom.hom
        (moduleCatBaseChangeTmul Λ g s
          (N := ((firstOrderTransport.{u} e he hD h).functor.obj M).obj) m) =
      moduleCatBaseChangeTmul Λ g s m :=
  moduleCatBaseChangeCompFirstOrder_inv_app_hom_tmul g he
    (by rw [← hge, ← map_mul, he, map_zero]) hge (map_baseChange_apply g.hom D) M.obj s m

/-- **Base change is compatible with inner changes of the derivation**: the comparison over `S`
given by `b` corresponds to the comparison over `R` given by `b`. -/
theorem firstOrderTransportInnerIso_trans_firstOrderTransportBaseChange (b : Λ)
    (hb : D' = D + innerDerivation k b) :
    Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterBaseChange.{w, v, u} g hχ)
        (firstOrderTransportInnerIso e' _ hD hD'
          (firstOrderCharacter_eq_of_comp_eq e he D hge h hχ hχ') b hb) ≪≫
        firstOrderTransportBaseChange g he hge hD' _ hχ hχ' =
      firstOrderTransportBaseChange g he hge hD h hχ hχ' ≪≫
        Functor.isoWhiskerRight (firstOrderTransportInnerIso e he hD hD' h b hb)
          (relativeDiscreteCentralCharacterBaseChange g hχ') := by
  ext M : 4
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have h₁ := firstOrderTransportInnerIso_hom_app_hom e' he' (hD := hD) (hE := hD')
    (h := firstOrderCharacter_eq_of_comp_eq e he D hge h hχ hχ') b hb
    ((relativeDiscreteCentralCharacterBaseChange g hχ).obj M)
  have h₂ := firstOrderTransportInnerIso_hom_app_hom e he (hD := hD) (hE := hD') (h := h) b hb M
  have h₃ := congrArg (fun i => i.hom.app M.obj)
    (firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder g he he' hge
      (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom D') (b := 1 ⊗ₜ[k] b)
      (b' := 1 ⊗ₜ[k] b) (by simp) (baseChange_eq_add_innerDerivation R hb)
      (baseChange_eq_add_innerDerivation S hb))
  -- The maps underlying the base-change comparisons are those of all modules, by definition.
  exact (congrArg (· ≫ (moduleCatBaseChangeCompFirstOrder g he he' hge
    (map_baseChange_apply g.hom D')).hom.app M.obj) h₁).trans <| h₃.trans <|
      congrArg ((moduleCatBaseChangeCompFirstOrder g he he' hge
        (map_baseChange_apply g.hom D)).hom.app M.obj ≫ (moduleCatBaseChange Λ g).map ·) h₂.symm

end FirstOrder

section Mixed

variable (h : firstOrderCharacter (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) ⁅D, E⁆ χ = χ')
  (hχ : g.hom.comp χ = ψ) (hχ' : g.hom.comp χ' = ψ')

/-- **Mixed transport commutes with base change** along `g`, where the parameters `e` and `f` over
`R` become `e' = g e` and `f' = g f` over `S`. The comparison is the identity on tensors. -/
noncomputable def mixedTransportBaseChange :
    relativeDiscreteCentralCharacterBaseChange g hχ ⋙
        mixedTransport.{u} (e := e') (f := f') (by rw [← hge, ← map_mul, he, map_zero])
          (by rw [← hgf, ← map_mul, hf, map_zero]) hD hE
          (firstOrderCharacter_eq_of_comp_eq (e * f)
            (by rw [mul_mul_mul_comm, he, zero_mul]) ⁅D, E⁆ (by rw [map_mul, hge, hgf]) h hχ hχ') ≅
      mixedTransport.{u} he hf hD hE h ⋙ relativeDiscreteCentralCharacterBaseChange g hχ' :=
  ((relativeDiscreteCentralCharacterModules ψ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (moduleCatBaseChangeCompMixed g he hf (by rw [← hge, ← map_mul, he, map_zero])
        (by rw [← hgf, ← map_mul, hf, map_zero]) hge hgf (map_baseChange_apply g.hom D)
        (map_baseChange_apply g.hom E)))

/-- The map underlying the base-change comparison of mixed transport is the comparison
`CommAlgCat.moduleCatBaseChangeCompMixed` for mixed restrictions of scalars. -/
theorem mixedTransportBaseChange_hom_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    haveI he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
    haveI hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
    ((mixedTransportBaseChange g he hf hge hgf hD hE h hχ hχ').hom.app M).hom =
      (moduleCatBaseChangeCompMixed g he hf he' hf' hge hgf (map_baseChange_apply g.hom D)
        (map_baseChange_apply g.hom E)).hom.app M.obj :=
  (rfl)

/-- The base-change comparison of mixed transport is the identity on tensors. -/
theorem mixedTransportBaseChange_hom_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((mixedTransportBaseChange g he hf hge hgf hD hE h hχ hχ').hom.app M).hom.hom
        (moduleCatBaseChangeTmul Λ g s (N := M.obj) m) =
      moduleCatBaseChangeTmul Λ g s
        (N := (mixedRestriction he hf (baseChange R D) (baseChange R E)).obj M.obj) m := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
  have h₁ := moduleCatBaseChangeCompMixed_hom_app_hom_tmul g he hf he' hf' hge hgf
    (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom E) M.obj s m
  rw [← mixedTransportBaseChange_hom_app_hom g he hf hge hgf hD hE h hχ hχ' M] at h₁
  exact h₁

/-- **Base change is compatible with the comparisons of mixed transports** for changes of both
derivations by the inner derivations at `b` and `c`. -/
theorem mixedTransportInnerIso_trans_mixedTransportBaseChange (b c : Λ)
    (hb : D' = D + innerDerivation k b) (hc : E' = E + innerDerivation k c) :
    Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterBaseChange.{w, v, u} g hχ)
        (mixedTransportInnerIso _ _ (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
          (h := firstOrderCharacter_eq_of_comp_eq (e * f)
            (by rw [mul_mul_mul_comm, he, zero_mul]) ⁅D, E⁆ (by rw [map_mul, hge, hgf]) h hχ hχ')
            b c hb hc) ≪≫
        mixedTransportBaseChange g he hf hge hgf hD' hE' _ hχ hχ' =
      mixedTransportBaseChange g he hf hge hgf hD hE h hχ hχ' ≪≫
        Functor.isoWhiskerRight
          (mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE') (h := h)
            b c hb hc) (relativeDiscreteCentralCharacterBaseChange g hχ') := by
  ext M : 4
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
  have h₁ := mixedTransportInnerIso_hom_app_hom he' hf' (hD := hD) (hE := hE) (hD' := hD')
    (hE' := hE') (h := firstOrderCharacter_eq_of_comp_eq (e * f)
      (by rw [mul_mul_mul_comm, he, zero_mul]) ⁅D, E⁆ (by rw [map_mul, hge, hgf]) h hχ hχ')
    b c hb hc ((relativeDiscreteCentralCharacterBaseChange g hχ).obj M)
  have h₂ := mixedTransportInnerIso_hom_app_hom he hf (hD := hD) (hE := hE) (hD' := hD')
    (hE' := hE') (h := h) b c hb hc M
  have h₃ := congrArg (fun i => i.hom.app M.obj)
    (mixedRestrictionInnerIso_trans_moduleCatBaseChangeCompMixed g he hf he' hf' hge hgf
      (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom E)
      (map_baseChange_apply g.hom D') (map_baseChange_apply g.hom E')
      (b := 1 ⊗ₜ[k] b) (c := 1 ⊗ₜ[k] c) (b' := 1 ⊗ₜ[k] b) (c' := 1 ⊗ₜ[k] c) (by simp) (by simp)
      (baseChange_eq_add_innerDerivation R hb) (baseChange_eq_add_innerDerivation R hc)
      (baseChange_eq_add_innerDerivation S hb) (baseChange_eq_add_innerDerivation S hc))
  -- The maps underlying the base-change comparisons are those of all modules, by definition.
  exact (congrArg (· ≫ (moduleCatBaseChangeCompMixed g he hf he' hf' hge hgf
    (map_baseChange_apply g.hom D') (map_baseChange_apply g.hom E')).hom.app M.obj) h₁).trans <|
      h₃.trans <| congrArg ((moduleCatBaseChangeCompMixed g he hf he' hf' hge hgf
        (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom E)).hom.app M.obj ≫
          (moduleCatBaseChange Λ g).map ·) h₂.symm

end Mixed

end Fiber

end CommAlgCat
