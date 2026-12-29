/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Mixed
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.BaseChange
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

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
comparisons for derivations which differ by inner derivations, and the mixed square is compatible
with the mixed compositors. No flatness is assumed.

The squares are those of restriction of scalars for all modules
(`CommAlgCat.moduleCatBaseChangeCompFirstOrder` and `CommAlgCat.moduleCatBaseChangeCompMixed`),
restricted to the character fibers. The scalars and the characters over `S` are given up to
equalities, so that the squares can be pasted.

## Main definitions

* `CommAlgCat.firstOrderTransportBaseChangeIso`: the square for first-order transport.
* `CommAlgCat.mixedTransportBaseChangeIso`: the square for mixed transport.

## Main results

* `CommAlgCat.mixedTransportIso_trans_mixedTransportBaseChangeIso`: compatibility with the mixed
  compositors.
* `CommAlgCat.firstOrderTransportInnerIso_trans_firstOrderTransportBaseChangeIso` and
  `CommAlgCat.mixedTransportInnerIso_trans_mixedTransportBaseChangeIso`: compatibility with changes
  of the derivations by inner derivations.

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
  [TopologicalSpace Λ] {R S : CommAlgCat.{u} k} (g : R ⟶ S)

variable {e f : R} (he : e * e = 0) (hf : f * f = 0) {e' f' : S}
  (hge : g.hom e = e') (hgf : g.hom f = f') {D E D' E' : derivationLieAlgebra k Λ}
  (hD : Continuous (D : Module.End k Λ)) (hE : Continuous (E : Module.End k Λ))
  (hD' : Continuous (D' : Module.End k Λ)) (hE' : Continuous (E' : Module.End k Λ))
  {χ χ' : Subalgebra.center k Λ →ₐ[k] R} {ψ ψ' : Subalgebra.center k Λ →ₐ[k] S}

-- The lemmas below on components are not simp lemmas: `simp` first rewrites the objects in the
-- types of their left-hand sides, by the lemmas on the objects of the functors.

section FirstOrder

variable (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ') (hχ : g.hom.comp χ = ψ)
  (hχ' : g.hom.comp χ' = ψ')

/-- **First-order transport commutes with base change** along `g`, where the parameter `e` over `R`
becomes `e' = g e` over `S`. The comparison is the identity on tensors. -/
noncomputable def firstOrderTransportBaseChangeIso :
    relativeDiscreteCentralCharacterBaseChange g hχ ⋙
        (firstOrderTransport.{u} e' _ hD
          (Derivation.firstOrderCharacter_eq_of_comp_eq _ e he hge h hχ hχ')).functor ≅
      (firstOrderTransport.{u} e he hD h).functor ⋙
        relativeDiscreteCentralCharacterBaseChange g hχ' :=
  ((relativeDiscreteCentralCharacterModules ψ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (moduleCatBaseChangeCompFirstOrder g he hge (map_baseChange_apply g.hom D)))

/-- The map underlying the base-change comparison of first-order transport is the comparison
`CommAlgCat.moduleCatBaseChangeCompFirstOrder` for restrictions of scalars. -/
theorem firstOrderTransportBaseChangeIso_hom_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((firstOrderTransportBaseChangeIso g he hge hD h hχ hχ').hom.app M).hom =
      (moduleCatBaseChangeCompFirstOrder g he hge (map_baseChange_apply g.hom D)).hom.app M.obj :=
  (rfl)

/-- The map underlying the inverse base-change comparison of first-order transport is the inverse of
`CommAlgCat.moduleCatBaseChangeCompFirstOrder`. -/
theorem firstOrderTransportBaseChangeIso_inv_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((firstOrderTransportBaseChangeIso g he hge hD h hχ hχ').inv.app M).hom =
      (moduleCatBaseChangeCompFirstOrder g he hge (map_baseChange_apply g.hom D)).inv.app M.obj :=
  (rfl)

/-- The base-change comparison of first-order transport is the identity on tensors. -/
theorem firstOrderTransportBaseChangeIso_hom_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((firstOrderTransportBaseChangeIso g he hge hD h hχ hχ').hom.app M).hom.hom
        (moduleCatBaseChangeTmul Λ g s m) =
      moduleCatBaseChangeTmul Λ g s
        (N := ((firstOrderTransport.{u} e he hD h).functor.obj M).obj) m := by
  have h₁ := moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul g he hge
    (map_baseChange_apply g.hom D) M.obj s m
  rw [firstOrderTransportBaseChangeIso_hom_app_hom]
  -- The modules underlying the transport and the base change of `M` are the restriction of scalars
  -- and the base change of `M.obj`, by definition, so `h₁` is the goal up to unfolding.
  exact h₁

/-- The inverse base-change comparison of first-order transport is the identity on tensors. -/
theorem firstOrderTransportBaseChangeIso_inv_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((firstOrderTransportBaseChangeIso g he hge hD h hχ hχ').inv.app M).hom.hom
        (moduleCatBaseChangeTmul Λ g s
          (N := ((firstOrderTransport.{u} e he hD h).functor.obj M).obj) m) =
      moduleCatBaseChangeTmul Λ g s m := by
  have h₁ := moduleCatBaseChangeCompFirstOrder_inv_app_hom_tmul g he hge
    (map_baseChange_apply g.hom D) M.obj s m
  rw [firstOrderTransportBaseChangeIso_inv_app_hom]
  -- The modules underlying the transport and the base change of `M` are the restriction of scalars
  -- and the base change of `M.obj`, by definition, so `h₁` is the goal up to unfolding.
  exact h₁

/-- **Base change is compatible with inner changes of the derivation**: the comparison over `S`
given by `b` corresponds to the comparison over `R` given by `b`. -/
theorem firstOrderTransportInnerIso_trans_firstOrderTransportBaseChangeIso (b : Λ)
    (hb : D' = D + innerDerivation k b) :
    Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterBaseChange.{w, v, u} g hχ)
        (firstOrderTransportInnerIso e' _ hD hD'
          (Derivation.firstOrderCharacter_eq_of_comp_eq _ e he hge h hχ hχ') b hb) ≪≫
        firstOrderTransportBaseChangeIso g he hge hD' _ hχ hχ' =
      firstOrderTransportBaseChangeIso g he hge hD h hχ hχ' ≪≫
        Functor.isoWhiskerRight (firstOrderTransportInnerIso e he hD hD' h b hb)
          (relativeDiscreteCentralCharacterBaseChange g hχ') := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  -- The transports and the base changes of fibers are the lifts of the functors on all modules, by
  -- definition.
  exact ObjectProperty.isoWhiskerLeft_lift_trans
    (firstOrderRestrictionInnerIso_trans_moduleCatBaseChangeCompFirstOrder g he hge
      (map_baseChange_apply g.hom D) (b := 1 ⊗ₜ[k] b) (b' := 1 ⊗ₜ[k] b) (by simp)
      (baseChange_eq_add_innerDerivation R hb) (baseChange_eq_add_innerDerivation S hb))
    (firstOrderTransportInnerIso_hom_app_hom e' he' b hb)
    (firstOrderTransportBaseChangeIso_hom_app_hom g he hge hD' _ hχ hχ')
    (firstOrderTransportBaseChangeIso_hom_app_hom g he hge hD h hχ hχ')
    (firstOrderTransportInnerIso_hom_app_hom e he b hb)

end FirstOrder

section Mixed

variable (h : (restrictCenter k Λ ⁅D, E⁆).firstOrderCharacter (e * f)
    (by rw [mul_mul_mul_comm, he, zero_mul]) χ = χ')
  (hχ : g.hom.comp χ = ψ) (hχ' : g.hom.comp χ' = ψ')

/-- **Mixed transport commutes with base change** along `g`, where the parameters `e` and `f` over
`R` become `e' = g e` and `f' = g f` over `S`. The comparison is the identity on tensors. -/
noncomputable def mixedTransportBaseChangeIso :
    relativeDiscreteCentralCharacterBaseChange g hχ ⋙
        mixedTransport.{u} (e := e') (f := f') (by rw [← hge, ← map_mul, he, map_zero])
          (by rw [← hgf, ← map_mul, hf, map_zero]) hD hE
          (Derivation.firstOrderCharacter_eq_of_comp_eq _ (e * f)
            (by rw [mul_mul_mul_comm, he, zero_mul]) (by rw [map_mul, hge, hgf]) h hχ hχ') ≅
      mixedTransport.{u} he hf hD hE h ⋙ relativeDiscreteCentralCharacterBaseChange g hχ' :=
  ((relativeDiscreteCentralCharacterModules ψ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (moduleCatBaseChangeCompMixed g he hf hge hgf (map_baseChange_apply g.hom D)
        (map_baseChange_apply g.hom E)))

/-- The map underlying the base-change comparison of mixed transport is the comparison
`CommAlgCat.moduleCatBaseChangeCompMixed` for mixed restrictions of scalars. -/
theorem mixedTransportBaseChangeIso_hom_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((mixedTransportBaseChangeIso g he hf hge hgf hD hE h hχ hχ').hom.app M).hom =
      (moduleCatBaseChangeCompMixed g he hf hge hgf (map_baseChange_apply g.hom D)
        (map_baseChange_apply g.hom E)).hom.app M.obj :=
  (rfl)

/-- The map underlying the inverse base-change comparison of mixed transport is the inverse of
`CommAlgCat.moduleCatBaseChangeCompMixed`. -/
theorem mixedTransportBaseChangeIso_inv_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((mixedTransportBaseChangeIso g he hf hge hgf hD hE h hχ hχ').inv.app M).hom =
      (moduleCatBaseChangeCompMixed g he hf hge hgf (map_baseChange_apply g.hom D)
        (map_baseChange_apply g.hom E)).inv.app M.obj :=
  (rfl)

/-- The base-change comparison of mixed transport is the identity on tensors. -/
theorem mixedTransportBaseChangeIso_hom_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((mixedTransportBaseChangeIso g he hf hge hgf hD hE h hχ hχ').hom.app M).hom.hom
        (moduleCatBaseChangeTmul Λ g s (N := M.obj) m) =
      moduleCatBaseChangeTmul Λ g s
        (N := (mixedRestriction he hf (baseChange R D) (baseChange R E)).obj M.obj) m := by
  have h₁ := moduleCatBaseChangeCompMixed_hom_app_hom_tmul g he hf hge hgf
    (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom E) M.obj s m
  rw [mixedTransportBaseChangeIso_hom_app_hom]
  -- The modules underlying the mixed transport and the base change of `M` are the mixed restriction
  -- and the base change of `M.obj`, by definition, so `h₁` is the goal up to unfolding.
  exact h₁

/-- The inverse base-change comparison of mixed transport is the identity on tensors. -/
theorem mixedTransportBaseChangeIso_inv_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((mixedTransportBaseChangeIso g he hf hge hgf hD hE h hχ hχ').inv.app M).hom.hom
        (moduleCatBaseChangeTmul Λ g s
          (N := (mixedRestriction he hf (baseChange R D) (baseChange R E)).obj M.obj) m) =
      moduleCatBaseChangeTmul Λ g s (N := M.obj) m := by
  have h₁ := moduleCatBaseChangeCompMixed_inv_app_hom_tmul g he hf hge hgf
    (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom E) M.obj s m
  rw [mixedTransportBaseChangeIso_inv_app_hom]
  -- The modules underlying the mixed transport and the base change of `M` are the mixed restriction
  -- and the base change of `M.obj`, by definition, so `h₁` is the goal up to unfolding.
  exact h₁

/-- **Base change is compatible with the mixed compositors**: under them, the comparison for mixed
transport is the comparison for first-order transport along the bracket `⁅D, E⁆`, with parameters
`e * f` and `e' * f'`. -/
theorem mixedTransportIso_trans_mixedTransportBaseChangeIso
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ)) :
    Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterBaseChange.{w, v, u} g hχ)
        (mixedTransportIso _ _ (hD := hD) (hE := hE)
          (h := Derivation.firstOrderCharacter_eq_of_comp_eq _ (e * f)
            (by rw [mul_mul_mul_comm, he, zero_mul]) (by rw [map_mul, hge, hgf]) h hχ hχ') hDE) ≪≫
        mixedTransportBaseChangeIso g he hf hge hgf hD hE h hχ hχ' =
      firstOrderTransportBaseChangeIso g (by rw [mul_mul_mul_comm, he, zero_mul])
          (by rw [map_mul, hge, hgf]) hDE h hχ hχ' ≪≫
        Functor.isoWhiskerRight (mixedTransportIso he hf (hD := hD) (hE := hE) (h := h) hDE)
          (relativeDiscreteCentralCharacterBaseChange g hχ') := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
  have hef : e * f * (e * f) = 0 := by rw [mul_mul_mul_comm, he, zero_mul]
  have hgef : g.hom (e * f) = e' * f' := by rw [map_mul, hge, hgf]
  -- The square for all modules, with the scalar extensions of `⁅D, E⁆` in place of the brackets of
  -- the scalar extensions.
  have key := mixedRestrictionIso_trans_moduleCatBaseChangeCompMixed g he hf hge hgf
    (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom E)
  have hcongr := restrictScalarsCongr_trans_moduleCatBaseChangeCompFirstOrder g hef hgef
    (map_baseChange_apply g.hom ⁅D, E⁆) (baseChange_lie R D E) (baseChange_lie S D E)
  -- The transports and the base changes of fibers are the lifts of the functors on all modules, by
  -- definition.
  refine ObjectProperty.isoWhiskerLeft_lift_trans
    (α := ModuleCat.restrictScalarsCongr (by rw [baseChange_lie]) ≪≫
      mixedRestrictionIso he hf (baseChange R D) (baseChange R E))
    (α' := ModuleCat.restrictScalarsCongr (by rw [baseChange_lie]) ≪≫
      mixedRestrictionIso he' hf' (baseChange S D) (baseChange S E)) ?_
    (mixedTransportIso_hom_app_hom he' hf' hDE)
    (mixedTransportBaseChangeIso_hom_app_hom g he hf hge hgf hD hE h hχ hχ')
    (firstOrderTransportBaseChangeIso_hom_app_hom g hef hgef hDE h hχ hχ')
    (mixedTransportIso_hom_app_hom he hf hDE)
  rw [Functor.isoWhiskerLeft_trans, Iso.trans_assoc, key, ← Iso.trans_assoc, hcongr,
    Iso.trans_assoc, ← Functor.isoWhiskerRight_trans]

/-- **Base change is compatible with the comparisons of mixed transports** for changes of both
derivations by the inner derivations at `b` and `c`. -/
theorem mixedTransportInnerIso_trans_mixedTransportBaseChangeIso (b c : Λ)
    (hb : D' = D + innerDerivation k b) (hc : E' = E + innerDerivation k c) :
    Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterBaseChange.{w, v, u} g hχ)
        (mixedTransportInnerIso _ _ (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
          (h := Derivation.firstOrderCharacter_eq_of_comp_eq _ (e * f)
            (by rw [mul_mul_mul_comm, he, zero_mul]) (by rw [map_mul, hge, hgf]) h hχ hχ')
            b c hb hc) ≪≫
        mixedTransportBaseChangeIso g he hf hge hgf hD' hE' _ hχ hχ' =
      mixedTransportBaseChangeIso g he hf hge hgf hD hE h hχ hχ' ≪≫
        Functor.isoWhiskerRight
          (mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE') (h := h)
            b c hb hc) (relativeDiscreteCentralCharacterBaseChange g hχ') := by
  have he' : e' * e' = 0 := by rw [← hge, ← map_mul, he, map_zero]
  have hf' : f' * f' = 0 := by rw [← hgf, ← map_mul, hf, map_zero]
  -- The transports and the base changes of fibers are the lifts of the functors on all modules, by
  -- definition.
  exact ObjectProperty.isoWhiskerLeft_lift_trans
    (mixedRestrictionInnerIso_trans_moduleCatBaseChangeCompMixed g he hf hge hgf
      (map_baseChange_apply g.hom D) (map_baseChange_apply g.hom E)
      (b := 1 ⊗ₜ[k] b) (c := 1 ⊗ₜ[k] c) (b' := 1 ⊗ₜ[k] b) (c' := 1 ⊗ₜ[k] c) (by simp) (by simp)
      (baseChange_eq_add_innerDerivation R hb) (baseChange_eq_add_innerDerivation R hc)
      (baseChange_eq_add_innerDerivation S hb) (baseChange_eq_add_innerDerivation S hc))
    (mixedTransportInnerIso_hom_app_hom he' hf' b c hb hc)
    (mixedTransportBaseChangeIso_hom_app_hom g he hf hge hgf hD' hE' _ hχ hχ')
    (mixedTransportBaseChangeIso_hom_app_hom g he hf hge hgf hD hE h hχ hχ')
    (mixedTransportInnerIso_hom_app_hom he hf b c hb hc)

end Mixed

end CommAlgCat
