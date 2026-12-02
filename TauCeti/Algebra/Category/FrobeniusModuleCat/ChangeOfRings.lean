/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars

/-!
# Scalar extension of linearized Frobenius modules

Let `f : R →+* S` be a ring homomorphism intertwining endomorphisms `σ : R →+* R` and
`τ : S →+* S`, meaning `τ ∘ f = f ∘ σ`. Extension of scalars along `f` induces a functor

`TauCeti.FrobeniusModuleCat.extendScalars f h : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat τ`

sending `(M, L)` to `S ⊗_{R,f} M` with the composite linearization
`S ⊗_{S,τ} (S ⊗_{R,f} M) ≅ S ⊗_{R,τ∘f} M = S ⊗_{R,f∘σ} M ≅ S ⊗_{R,f} (R ⊗_{R,σ} M) ≅ S ⊗_{R,f} M`.
Its semilinear Frobenius acts on pure tensors by `s ⊗ m ↦ τ s ⊗ F m`
(`TauCeti.FrobeniusModuleCat.extendScalars_frobenius_tmul`).

This functor is symmetric monoidal (`Braided`), preserves the finite, finite projective and finite
free subcategories, and is compatible with the duals of finite projective modules through
`CategoryTheory.Functor.mapRightDualIso`, whose component acts on pure tensors by
`(s ⊗ φ)(t ⊗ m) = s * t * f (φ m)`
(`TauCeti.FrobeniusModuleCat.extendScalars_mapRightDualIso_hom_tmul`). It also carries monoidal
unit and composition comparisons (`TauCeti.FrobeniusModuleCat.extendScalarsId` and
`TauCeti.FrobeniusModuleCat.extendScalarsComp`) satisfying the pseudofunctor coherences.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

section Functor

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : τ.comp f = f.comp σ)

/-- Extension of scalars of a linearized Frobenius module `M` along a commuting ring map
`f : R →+* S` (`τ ∘ f = f ∘ σ`). -/
@[expose] noncomputable def extendScalarsObj (M : FrobeniusModuleCat σ) : FrobeniusModuleCat τ where
  carrier := (ModuleCat.extendScalars f).obj M.carrier
  linearization :=
    (ModuleCat.extendScalarsComp f τ).symm.app M.carrier ≪≫
      (ModuleCat.extendScalarsComp' σ f (τ.comp f) h).app M.carrier ≪≫
      (ModuleCat.extendScalars f).mapIso M.linearization

/-- Extension of scalars along a commuting ring homomorphism `f : R →+* S` (`τ ∘ f = f ∘ σ`) as a
functor `TauCeti.FrobeniusModuleCat σ ⥤ TauCeti.FrobeniusModuleCat τ`. -/
@[expose] noncomputable def extendScalars : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat τ where
  obj := extendScalarsObj f h
  map g := homMk ((ModuleCat.extendScalars f).map g.hom.f) <| by
    have h₁ := (ModuleCat.extendScalarsComp f τ).inv.naturality g.hom.f
    have h₂ := (ModuleCat.extendScalarsComp' σ f (τ.comp f) h).hom.naturality g.hom.f
    have h₃ := congrArg (ModuleCat.extendScalars f).map (map_hom_f_comp_linearization_hom g)
    simp only [Functor.comp_map] at h₁ h₂
    simp only [Functor.map_comp] at h₃
    simp only [extendScalarsObj, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  map_id M := hom_ext ((homMk_hom_f _ _).trans ((ModuleCat.extendScalars f).map_id M.carrier))
  map_comp {M N P} _ _ := hom_ext <| by
    simp only [comp_hom_f, Functor.map_comp]
    exact (homMk_hom_f (M := extendScalarsObj f h M) (N := extendScalarsObj f h P) _ _).trans <|
      congrArg₂ (fun (x : (ModuleCat.extendScalars f).obj M.carrier ⟶
            (ModuleCat.extendScalars f).obj N.carrier)
          (y : (ModuleCat.extendScalars f).obj N.carrier ⟶
            (ModuleCat.extendScalars f).obj P.carrier) ↦ x ≫ y)
        (homMk_hom_f (M := extendScalarsObj f h M) (N := extendScalarsObj f h N) _ _).symm
        (homMk_hom_f (M := extendScalarsObj f h N) (N := extendScalarsObj f h P) _ _).symm

@[simp] theorem extendScalars_obj_carrier (M : FrobeniusModuleCat σ) :
    ((extendScalars f h).obj M).carrier = (ModuleCat.extendScalars f).obj M.carrier := (rfl)

@[simp] theorem extendScalars_map_hom_f {M N : FrobeniusModuleCat σ} (g : M ⟶ N) :
    ((extendScalars f h).map g).hom.f = (ModuleCat.extendScalars f).map g.hom.f :=
  homMk_hom_f _ _

/-- On `1 ⊗ m`, the Frobenius of a scalar-extended module acts by `1 ⊗ F m`. -/
theorem extendScalars_frobenius_one_tmul (M : FrobeniusModuleCat σ) (m : M.carrier) :
    ((extendScalars f h).obj M).frobenius ((1 : S) ⊗ₜ[R, f] m) =
      (1 : S) ⊗ₜ[R, f] M.frobenius m := by
  have hinv : (ModuleCat.extendScalarsComp f τ).inv.app M.carrier
      ((1 : S) ⊗ₜ ((1 : S) ⊗ₜ[R, f] m)) = (1 : S) ⊗ₜ[R, τ.comp f] m :=
    (congrArg ((ModuleCat.extendScalarsComp f τ).inv.app M.carrier)
      (ModuleCat.extendScalarsComp_hom_app_one_tmul f τ M.carrier m).symm).trans
        ((ModuleCat.extendScalarsComp f τ).hom_inv_id_app_apply M.carrier _)
  have hcomp : ∀ (g : R →+* S) (hg : g = f.comp σ),
      (ModuleCat.extendScalarsComp' σ f g hg).hom.app M.carrier ((1 : S) ⊗ₜ[R, g] m) =
        ((1 : S) ⊗ₜ[R, f] ((1 : R) ⊗ₜ m) :
          (ModuleCat.extendScalars f).obj ((ModuleCat.extendScalars σ).obj M.carrier)) := by
    rintro _ rfl
    rw [ModuleCat.extendScalarsComp'_rfl]
    exact ModuleCat.extendScalarsComp_hom_app_one_tmul σ f M.carrier m
  have hlin : ((extendScalars f h).obj M).linearization.hom ((1 : S) ⊗ₜ ((1 : S) ⊗ₜ[R, f] m)) =
      ((ModuleCat.extendScalars f).map M.linearization.hom)
        (((ModuleCat.extendScalarsComp' σ f (τ.comp f) h).hom.app M.carrier)
          (((ModuleCat.extendScalarsComp f τ).inv.app M.carrier)
            ((1 : S) ⊗ₜ ((1 : S) ⊗ₜ[R, f] m)))) := rfl
  have hstep := congrArg ((ModuleCat.extendScalars f).map M.linearization.hom)
    ((congrArg ((ModuleCat.extendScalarsComp' σ f (τ.comp f) h).hom.app M.carrier) hinv).trans
      (hcomp (τ.comp f) h))
  refine (frobenius_apply ((extendScalars f h).obj M) ((1 : S) ⊗ₜ[R, f] m)).trans
    (hlin.trans (hstep.trans ?_))
  exact (ModuleCat.ExtendScalars.map_tmul f M.linearization.hom (1 : S) _).trans
    (congrArg ((1 : S) ⊗ₜ[R, f] ·) (M.frobenius_apply m).symm)

/-- On pure tensors `s ⊗ m`, the Frobenius of a scalar-extended module acts by `τ s ⊗ F m`. -/
@[simp]
theorem extendScalars_frobenius_tmul (M : FrobeniusModuleCat σ) (s : S) (m : M.carrier) :
    ((extendScalars f h).obj M).frobenius (s ⊗ₜ[R, f] m) = τ s ⊗ₜ[R, f] M.frobenius m := by
  have h1 := ((ModuleCat.ExtendScalars.smul_tmul f (M := M.carrier) s 1 m).trans
    (congrArg (· ⊗ₜ[R, f] m) (mul_one s))).symm
  have h2 := ((ModuleCat.ExtendScalars.smul_tmul f (M := M.carrier) (τ s) 1
    (M.frobenius m)).trans (congrArg (· ⊗ₜ[R, f] M.frobenius m) (mul_one (τ s)))).symm
  exact (congrArg ((extendScalars f h).obj M).frobenius h1).trans <|
    (map_smulₛₗ ((extendScalars f h).obj M).frobenius s _).trans <|
      (congrArg (fun x : (ModuleCat.extendScalars f).obj M.carrier ↦ τ s • x)
        (extendScalars_frobenius_one_tmul f h M m)).trans h2.symm

end Functor

section Monoidal

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : τ.comp f = f.comp σ)

/-- Scalar extension of linearized Frobenius modules is strong monoidal, with unit and tensor
comparisons inherited from `ModuleCat.extendScalars`. -/
noncomputable instance : (extendScalars f h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMkOfFrobenius (Functor.Monoidal.εIso (ModuleCat.extendScalars f)) fun (s : S) ↦ by
        have hε (a : S) : (Functor.Monoidal.εIso (ModuleCat.extendScalars f)).hom a =
            a ⊗ₜ[R, f] (1 : R) :=
          ModuleCat.extendScalars_ε_apply f a
        have hf := extendScalars_frobenius_tmul f h (𝟙_ (FrobeniusModuleCat σ)) s (1 : R)
        rw [tensorUnit_frobenius_apply, map_one] at hf
        exact (congrArg (Functor.Monoidal.εIso (ModuleCat.extendScalars f)).hom
          (tensorUnit_frobenius_apply s)).trans
            ((hε (τ s)).trans (hf.symm.trans (congrArg _ (hε s).symm)))
      μIso M N := isoMkOfFrobenius
        (Functor.Monoidal.μIso (ModuleCat.extendScalars f) M.carrier N.carrier) fun x ↦ by
          let μMap : ((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).carrier →ₗ[S]
              ((extendScalars f h).obj (M ⊗ N)).carrier :=
            (Functor.Monoidal.μIso (ModuleCat.extendScalars f) M.carrier N.carrier).hom.hom
          have hμ (t₁ t₂ : S) (x₁ : M.carrier) (x₂ : N.carrier) :
              μMap (TensorProduct.tmul S
                (M := ((extendScalars f h).obj M).carrier)
                (N := ((extendScalars f h).obj N).carrier)
                (t₁ ⊗ₜ[R, f] x₁) (t₂ ⊗ₜ[R, f] x₂)) =
                (t₁ * t₂) ⊗ₜ[R, f]
                  (TensorProduct.tmul R (M := M.carrier) (N := N.carrier) x₁ x₂ :
                    (M ⊗ N).carrier) :=
            ModuleCat.extendScalars_μ_tmul f M.carrier N.carrier t₁ t₂ x₁ x₂
          have haddR (u : ((extendScalars f h).obj M).carrier)
              (v₁ v₂ : ((extendScalars f h).obj N).carrier) :
              μMap (u ⊗ₜ[S] (v₁ + v₂)) = μMap (u ⊗ₜ[S] v₁) + μMap (u ⊗ₜ[S] v₂) :=
            (congrArg μMap (tmul_add u v₁ v₂)).trans (map_add μMap _ _)
          have haddL (u₁ u₂ : ((extendScalars f h).obj M).carrier)
              (v : ((extendScalars f h).obj N).carrier) :
              μMap ((u₁ + u₂) ⊗ₜ[S] v) = μMap (u₁ ⊗ₜ[S] v) + μMap (u₂ ⊗ₜ[S] v) :=
            (congrArg μMap (add_tmul u₁ u₂ v)).trans (map_add μMap _ _)
          have hmain (a : ((extendScalars f h).obj M).carrier)
              (b : ((extendScalars f h).obj N).carrier) :
              μMap (((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).frobenius
                  (a ⊗ₜ[S] b)) =
                ((extendScalars f h).obj (M ⊗ N)).frobenius (μMap (a ⊗ₜ[S] b)) := by
            refine (congrArg μMap (tensor_frobenius_tmul _ _ a b)).trans ?_
            induction a using TensorProduct.inductionOn with
            | tmul s₁ m₁ =>
              induction b using TensorProduct.inductionOn with
              | tmul s₂ m₂ =>
                let r₁ : S := s₁; let r₂ : S := s₂
                refine (congrArg μMap (congrArg₂ (TensorProduct.tmul S
                    (M := ((extendScalars f h).obj M).carrier)
                    (N := ((extendScalars f h).obj N).carrier))
                  (extendScalars_frobenius_tmul f h M r₁ m₁)
                  (extendScalars_frobenius_tmul f h N r₂ m₂))).trans
                  ((hμ (τ r₁) (τ r₂) (M.frobenius m₁) (N.frobenius m₂)).trans ?_)
                exact (congrArg₂ (fun (a : S) (b : (M.carrier ⊗ N.carrier : ModuleCat R)) ↦
                    a ⊗ₜ[R, f] b) (map_mul τ r₁ r₂).symm
                  (tensor_frobenius_tmul M N m₁ m₂).symm).trans
                  ((extendScalars_frobenius_tmul f h (M ⊗ N) (r₁ * r₂)
                    (TensorProduct.tmul R m₁ m₂)).symm.trans
                      (congrArg ((extendScalars f h).obj (M ⊗ N)).frobenius (hμ r₁ r₂ m₁ m₂).symm))
              | add b₁ b₂ hb₁ hb₂ =>
                exact (congrArg (fun v : ((extendScalars f h).obj N).carrier ↦
                    μMap (((extendScalars f h).obj M).frobenius (s₁ ⊗ₜ[R, f] m₁) ⊗ₜ[S] v))
                  (map_add _ b₁ b₂)).trans ((haddR _ _ _).trans ((congrArg₂ (· + ·) hb₁ hb₂).trans
                    ((map_add _ _ _).symm.trans (congrArg _ (haddR _ b₁ b₂).symm))))
            | add a₁ a₂ ha₁ ha₂ =>
              exact (congrArg (fun u : ((extendScalars f h).obj M).carrier ↦
                  μMap (u ⊗ₜ[S] ((extendScalars f h).obj N).frobenius b))
                (map_add _ a₁ a₂)).trans ((haddL _ _ _).trans ((congrArg₂ (· + ·) ha₁ ha₂).trans
                  ((map_add _ _ _).symm.trans (congrArg _ (haddL a₁ a₂ b).symm))))
          exact LinearMap.congr_fun (TensorProduct.ext' (σ₁₂ := τ)
            (g := μMap.comp ((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).frobenius)
            (h := (((extendScalars f h).obj (M ⊗ N)).frobenius).comp μMap) hmain) x
      μIso_hom_natural_left {X Y} g N := hom_ext <| by
        have hnat :=
          Functor.LaxMonoidal.μ_natural_left (ModuleCat.extendScalars f) g.hom.f N.carrier
        simp only [comp_hom_f, whiskerRight_hom_f, extendScalars_map_hom_f]
        refine (congrArg (_ ≫ ·) (isoMkOfFrobenius_hom_hom_f
          (M := (extendScalars f h).obj Y ⊗ (extendScalars f h).obj N)
          (N := (extendScalars f h).obj (Y ⊗ N)) _ _)).trans ?_
        exact hnat.trans (congrArg (· ≫ _) (isoMkOfFrobenius_hom_hom_f
          (M := (extendScalars f h).obj X ⊗ (extendScalars f h).obj N)
          (N := (extendScalars f h).obj (X ⊗ N)) _ _).symm)
      μIso_hom_natural_right {X Y} M g := hom_ext <| by
        have hnat :=
          Functor.LaxMonoidal.μ_natural_right (ModuleCat.extendScalars f) M.carrier g.hom.f
        simp only [comp_hom_f, whiskerLeft_hom_f, extendScalars_map_hom_f]
        refine (congrArg (_ ≫ ·) (isoMkOfFrobenius_hom_hom_f
          (M := (extendScalars f h).obj M ⊗ (extendScalars f h).obj Y)
          (N := (extendScalars f h).obj (M ⊗ Y)) _ _)).trans ?_
        exact hnat.trans (congrArg (· ≫ _) (isoMkOfFrobenius_hom_hom_f
          (M := (extendScalars f h).obj M ⊗ (extendScalars f h).obj X)
          (N := (extendScalars f h).obj (M ⊗ X)) _ _).symm)
      associativity M N P := hom_ext <| by
        have hassoc := Functor.LaxMonoidal.associativity (ModuleCat.extendScalars f)
          M.carrier N.carrier P.carrier
        simp only [comp_hom_f, whiskerRight_hom_f, whiskerLeft_hom_f, associator_hom_hom_f,
          extendScalars_map_hom_f]
        refine Eq.trans ?_ (hassoc.trans ?_)
        · refine congrArg₂ (· ≫ ·)
            (congrArg (· ▷ ((extendScalars f h).obj P).carrier) (isoMkOfFrobenius_hom_hom_f
              (M := (extendScalars f h).obj M ⊗ (extendScalars f h).obj N)
              (N := (extendScalars f h).obj (M ⊗ N)) _ _))
            (congrArg (· ≫ (ModuleCat.extendScalars f).map (α_ M.carrier N.carrier P.carrier).hom)
              (isoMkOfFrobenius_hom_hom_f
                (M := (extendScalars f h).obj (M ⊗ N) ⊗ (extendScalars f h).obj P)
                (N := (extendScalars f h).obj ((M ⊗ N) ⊗ P)) _ _))
        · refine congrArg ((α_ ((extendScalars f h).obj M).carrier
              ((extendScalars f h).obj N).carrier ((extendScalars f h).obj P).carrier).hom ≫ ·) ?_
          exact congrArg₂ (· ≫ ·)
            (congrArg (((extendScalars f h).obj M).carrier ◁ ·) (isoMkOfFrobenius_hom_hom_f
              (M := (extendScalars f h).obj N ⊗ (extendScalars f h).obj P)
              (N := (extendScalars f h).obj (N ⊗ P)) _ _).symm)
            (isoMkOfFrobenius_hom_hom_f
              (M := (extendScalars f h).obj M ⊗ (extendScalars f h).obj (N ⊗ P))
              (N := (extendScalars f h).obj (M ⊗ (N ⊗ P))) _ _).symm
      left_unitality M := hom_ext <| by
        have hlu := Functor.LaxMonoidal.left_unitality (ModuleCat.extendScalars f) M.carrier
        simp only [comp_hom_f, whiskerRight_hom_f, leftUnitor_hom_hom_f, extendScalars_map_hom_f]
        exact hlu.trans <| congrArg₂ (· ≫ ·)
          (congrArg (· ▷ ((extendScalars f h).obj M).carrier) (isoMkOfFrobenius_hom_hom_f
            (M := 𝟙_ (FrobeniusModuleCat τ))
            (N := (extendScalars f h).obj (𝟙_ (FrobeniusModuleCat σ))) _ _).symm)
          (congrArg (· ≫ (ModuleCat.extendScalars f).map (λ_ M.carrier).hom)
            (isoMkOfFrobenius_hom_hom_f
              (M := (extendScalars f h).obj (𝟙_ (FrobeniusModuleCat σ)) ⊗ (extendScalars f h).obj M)
              (N := (extendScalars f h).obj (𝟙_ (FrobeniusModuleCat σ) ⊗ M)) _ _).symm)
      right_unitality M := hom_ext <| by
        have hru := Functor.LaxMonoidal.right_unitality (ModuleCat.extendScalars f) M.carrier
        simp only [comp_hom_f, whiskerLeft_hom_f, rightUnitor_hom_hom_f, extendScalars_map_hom_f]
        exact hru.trans <| congrArg₂ (· ≫ ·)
          (congrArg (((extendScalars f h).obj M).carrier ◁ ·) (isoMkOfFrobenius_hom_hom_f
            (M := 𝟙_ (FrobeniusModuleCat τ))
            (N := (extendScalars f h).obj (𝟙_ (FrobeniusModuleCat σ))) _ _).symm)
          (congrArg (· ≫ (ModuleCat.extendScalars f).map (ρ_ M.carrier).hom)
            (isoMkOfFrobenius_hom_hom_f
              (M := (extendScalars f h).obj M ⊗ (extendScalars f h).obj (𝟙_ (FrobeniusModuleCat σ)))
              (N := (extendScalars f h).obj (M ⊗ 𝟙_ (FrobeniusModuleCat σ))) _ _).symm) }

@[simp] theorem extendScalars_ε_hom_f :
    (Functor.LaxMonoidal.ε (extendScalars f h)).hom.f =
      Functor.LaxMonoidal.ε (ModuleCat.extendScalars f) :=
  isoMkOfFrobenius_hom_hom_f _ _

@[simp] theorem extendScalars_η_hom_f :
    (Functor.OplaxMonoidal.η (extendScalars f h)).hom.f =
      Functor.OplaxMonoidal.η (ModuleCat.extendScalars f) :=
  isoMkOfFrobenius_inv_hom_f _ _

@[simp] theorem extendScalars_μ_hom_f (M N : FrobeniusModuleCat σ) :
    (Functor.LaxMonoidal.μ (extendScalars f h) M N).hom.f =
      Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier :=
  isoMkOfFrobenius_hom_hom_f _ _

@[simp] theorem extendScalars_δ_hom_f (M N : FrobeniusModuleCat σ) :
    (Functor.OplaxMonoidal.δ (extendScalars f h) M N).hom.f =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f) M.carrier N.carrier :=
  isoMkOfFrobenius_inv_hom_f _ _

/-- Scalar extension of linearized Frobenius modules is braided (symmetric) monoidal. -/
noncomputable instance : (extendScalars f h).Braided where
  braided M N := hom_ext <| by
    have hb := Functor.LaxBraided.braided (F := ModuleCat.extendScalars f)
      (X := M.carrier) (Y := N.carrier)
    simp only [comp_hom_f, extendScalars_μ_hom_f, extendScalars_map_hom_f, braiding_hom_hom_f]
    exact hb

end Monoidal

section IdComp

/-- Extension of scalars along the identity ring homomorphism is naturally isomorphic to the
identity functor on linearized Frobenius modules. -/
noncomputable def extendScalarsId {R : Type u} [CommRing R] (σ : R →+* R) :
    extendScalars (σ := σ) (τ := σ) (RingHom.id R) rfl ≅ 𝟭 (FrobeniusModuleCat σ) :=
  NatIso.ofComponents
    (fun M ↦ (isoMkOfFrobenius ((ModuleCat.extendScalarsId R).app M.carrier).symm fun m ↦ by
      have hinj := ModuleCat.extendScalarsId_inv_app_apply (R := R) M.carrier
      exact (hinj (M.frobenius m)).trans
        ((extendScalars_frobenius_one_tmul (σ := σ) (τ := σ) (RingHom.id R) rfl M m).symm.trans
          (congrArg ((extendScalars (σ := σ) (τ := σ) (RingHom.id R) rfl).obj M).frobenius
            (hinj m).symm))).symm)
    fun {X Y} g ↦ hom_ext <| by
      simp only [comp_hom_f, Functor.id_map, extendScalars_map_hom_f, Iso.symm_hom]
      refine (congrArg (_ ≫ ·) (isoMkOfFrobenius_inv_hom_f
        (M := Y) (N := (extendScalars (σ := σ) (τ := σ) (RingHom.id R) rfl).obj Y)
        ((ModuleCat.extendScalarsId R).app Y.carrier).symm _)).trans ?_
      exact ((ModuleCat.extendScalarsId R).hom.naturality g.hom.f).trans
        (congrArg (· ≫ _) (isoMkOfFrobenius_inv_hom_f
          (M := X) (N := (extendScalars (σ := σ) (τ := σ) (RingHom.id R) rfl).obj X)
          ((ModuleCat.extendScalarsId R).app X.carrier).symm _).symm)

@[simp] theorem extendScalarsId_hom_app_hom_f {R : Type u} [CommRing R] (σ : R →+* R)
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsId σ).hom.app M).hom.f = (ModuleCat.extendScalarsId R).hom.app M.carrier :=
  isoMkOfFrobenius_inv_hom_f _ _

@[simp] theorem extendScalarsId_inv_app_hom_f {R : Type u} [CommRing R] (σ : R →+* R)
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsId σ).inv.app M).hom.f = (ModuleCat.extendScalarsId R).inv.app M.carrier :=
  isoMkOfFrobenius_hom_hom_f _ _

instance {R : Type u} [CommRing R] (σ : R →+* R) :
    NatTrans.IsMonoidal (extendScalarsId σ).hom := by
  have hinv : NatTrans.IsMonoidal (extendScalarsId σ).inv := by
    refine ⟨hom_ext ?_, fun M N ↦ hom_ext ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext fun (r : R) ↦ ?_)
      simp only [Functor.id_obj, extendScalarsId_inv_app_hom_f, extendScalars_ε_hom_f,
        Functor.LaxMonoidal.id_ε, Category.id_comp]
      have h1 : r ⊗ₜ[R, RingHom.id R] (1 : R) =
          (1 : R) ⊗ₜ[R, RingHom.id R] r :=
        ((congrArg (· ⊗ₜ[R, RingHom.id R] (1 : R)) (mul_one r).symm).trans <|
          ((TensorProduct.smul_tmul r ((1 : R) :
              (ModuleCat.restrictScalars (RingHom.id R)).obj (ModuleCat.of R R)) (1 : R))).trans
            (congrArg ((1 : R) ⊗ₜ[R, RingHom.id R] ·) (smul_eq_mul r 1 |>.trans (mul_one r))))
      exact (ModuleCat.extendScalarsId_inv_app_apply (𝟙_ (ModuleCat R)) r).trans
        (h1.symm.trans (ModuleCat.extendScalars_ε_apply (RingHom.id R) r).symm)
    · refine ModuleCat.MonoidalCategory.tensor_ext fun m n ↦ ?_
      simp only [comp_hom_f, Functor.id_obj, Functor.LaxMonoidal.id_μ, tensorHom_hom_f,
        extendScalarsId_inv_app_hom_f, extendScalars_μ_hom_f]
      exact (ModuleCat.extendScalarsId_inv_app_apply (M.carrier ⊗ N.carrier) (m ⊗ₜ[R] n)).trans
        ((congrArg (fun x : R ↦ (x ⊗ₜ[R, RingHom.id R] (m ⊗ₜ[R] n) :
            (ModuleCat.extendScalars (RingHom.id R)).obj (M.carrier ⊗ N.carrier)))
          (one_mul (1 : R)).symm).trans
          ((ModuleCat.extendScalars_μ_tmul (RingHom.id R) M.carrier N.carrier 1 1 m n).symm.trans
            (congrArg (Functor.LaxMonoidal.μ (ModuleCat.extendScalars (RingHom.id R))
                M.carrier N.carrier).hom
              (congrArg₂ (· ⊗ₜ[R] ·)
                (ModuleCat.extendScalarsId_inv_app_apply M.carrier m).symm
                (ModuleCat.extendScalarsId_inv_app_apply N.carrier n).symm))))
  refine ⟨?_, fun M N ↦ ?_⟩
  · rw [← cancel_mono ((extendScalarsId σ).inv.app (𝟙_ (FrobeniusModuleCat σ))),
      Category.assoc, Iso.hom_inv_id_app, Category.comp_id, hinv.unit]
  · rw [← cancel_mono ((extendScalarsId σ).inv.app (M ⊗ N)), Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id, Category.assoc, hinv.tensor,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp

section Comp

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
  {σ₁ : R₁ →+* R₁} {σ₂ : R₂ →+* R₂} {σ₃ : R₃ →+* R₃}
  (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃)
  (h₁₂ : σ₂.comp f₁₂ = f₁₂.comp σ₁) (h₂₃ : σ₃.comp f₂₃ = f₂₃.comp σ₂)

/-- Extension of scalars along a composite ring homomorphism identifies with the composite of the
two scalar-extension functors. -/
noncomputable def extendScalarsComp :
    extendScalars (f₂₃.comp f₁₂)
        (by rw [← RingHom.comp_assoc, h₂₃, RingHom.comp_assoc, h₁₂, ← RingHom.comp_assoc]) ≅
      extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃ :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius ((ModuleCat.extendScalarsComp f₁₂ f₂₃).app M.carrier) fun x ↦ by
      let hcomp : σ₃.comp (f₂₃.comp f₁₂) = (f₂₃.comp f₁₂).comp σ₁ := by
        rw [← RingHom.comp_assoc, h₂₃, RingHom.comp_assoc, h₁₂, ← RingHom.comp_assoc]
      let compMap : ((extendScalars (f₂₃.comp f₁₂) hcomp).obj M).carrier →ₗ[R₃]
          ((extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃).obj M).carrier :=
        ((ModuleCat.extendScalarsComp f₁₂ f₂₃).app M.carrier).hom.hom
      have hmain : ∀ z : ((extendScalars (f₂₃.comp f₁₂) hcomp).obj M).carrier,
          compMap (((extendScalars (f₂₃.comp f₁₂) hcomp).obj M).frobenius z) =
            ((extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃).obj M).frobenius (compMap z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul r₃ m =>
          let s₃ : R₃ := r₃
          let y : (ModuleCat.extendScalars f₁₂).obj M.carrier :=
            (1 : R₂) ⊗ₜ[R₁, f₁₂] M.frobenius m
          let target : ((extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃).obj M).carrier :=
            (1 : R₃) ⊗ₜ[R₂, f₂₃] y
          have h1 := ((ModuleCat.ExtendScalars.smul_tmul (f₂₃.comp f₁₂) (M := M.carrier)
            s₃ (1 : R₃) m).trans
              (congrArg (fun x : R₃ ↦ x ⊗ₜ[R₁, f₂₃.comp f₁₂] m) (mul_one s₃))).symm
          have hL : compMap (((extendScalars (f₂₃.comp f₁₂) hcomp).obj M).frobenius
              ((r₃ : _) ⊗ₜ[R₁, f₂₃.comp f₁₂] m)) = σ₃ s₃ • target :=
            (congrArg compMap ((congrArg ((extendScalars (f₂₃.comp f₁₂) hcomp).obj M).frobenius
                h1).trans <| (map_smulₛₗ _ s₃ _).trans <|
                congrArg (fun x : (ModuleCat.extendScalars (f₂₃.comp f₁₂)).obj M.carrier ↦
                  σ₃ s₃ • x) (extendScalars_frobenius_one_tmul (f₂₃.comp f₁₂) hcomp M m))).trans
              ((LinearMap.map_smul_of_tower compMap (σ₃ s₃) _).trans
                (congrArg (σ₃ s₃ • ·) (ModuleCat.extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃
                  M.carrier (M.frobenius m))))
          have hR : ((extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃).obj M).frobenius
              (compMap ((r₃ : _) ⊗ₜ[R₁, f₂₃.comp f₁₂] m)) = σ₃ s₃ • target :=
            (congrArg ((extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃).obj M).frobenius
              ((congrArg compMap h1).trans ((LinearMap.map_smul_of_tower compMap s₃ _).trans
                (congrArg (s₃ • ·)
                  (ModuleCat.extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ M.carrier m))))).trans
              ((map_smulₛₗ _ s₃ _).trans (congrArg (σ₃ s₃ • ·)
                ((extendScalars_frobenius_one_tmul f₂₃ h₂₃ ((extendScalars f₁₂ h₁₂).obj M)
                  ((1 : R₂) ⊗ₜ[R₁, f₁₂] m)).trans
                  (congrArg (fun u : (ModuleCat.extendScalars f₁₂).obj M.carrier ↦
                    (1 : R₃) ⊗ₜ[R₂, f₂₃] u)
                    (extendScalars_frobenius_one_tmul f₁₂ h₁₂ M m)))))
          exact hL.trans hR.symm
        | add z₁ z₂ hz₁ hz₂ =>
          exact (congrArg compMap (map_add _ z₁ z₂)).trans ((map_add compMap _ _).trans
            ((congrArg₂ (· + ·) hz₁ hz₂).trans ((map_add _ _ _).symm.trans
              (congrArg _ (map_add compMap z₁ z₂).symm))))
      exact hmain x)
    fun {X Y} g ↦ hom_ext <| by
      simp only [comp_hom_f, Functor.comp_map, extendScalars_map_hom_f]
      refine (congrArg (_ ≫ ·) (isoMkOfFrobenius_hom_hom_f
        (M := (extendScalars (f₂₃.comp f₁₂) _).obj Y)
        (N := (extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃).obj Y)
        ((ModuleCat.extendScalarsComp f₁₂ f₂₃).app Y.carrier) _)).trans ?_
      exact ((ModuleCat.extendScalarsComp f₁₂ f₂₃).hom.naturality g.hom.f).trans
        (congrArg (· ≫ _) (isoMkOfFrobenius_hom_hom_f
          (M := (extendScalars (f₂₃.comp f₁₂) _).obj X)
          (N := (extendScalars f₁₂ h₁₂ ⋙ extendScalars f₂₃ h₂₃).obj X)
          ((ModuleCat.extendScalarsComp f₁₂ f₂₃).app X.carrier) _).symm)

@[simp] theorem extendScalarsComp_hom_app_hom_f (M : FrobeniusModuleCat σ₁) :
    ((extendScalarsComp f₁₂ f₂₃ h₁₂ h₂₃).hom.app M).hom.f =
      (ModuleCat.extendScalarsComp f₁₂ f₂₃).hom.app M.carrier :=
  isoMkOfFrobenius_hom_hom_f _ _

@[simp] theorem extendScalarsComp_inv_app_hom_f (M : FrobeniusModuleCat σ₁) :
    ((extendScalarsComp f₁₂ f₂₃ h₁₂ h₂₃).inv.app M).hom.f =
      (ModuleCat.extendScalarsComp f₁₂ f₂₃).inv.app M.carrier :=
  isoMkOfFrobenius_inv_hom_f _ _

/-- The composition isomorphism of scalar extension on linearized Frobenius modules is monoidal. -/
instance : NatTrans.IsMonoidal (extendScalarsComp f₁₂ f₂₃ h₁₂ h₂₃).hom where
  unit := hom_ext <| by
    have hunit := NatTrans.IsMonoidal.unit (τ := (ModuleCat.extendScalarsComp f₁₂ f₂₃).hom)
    simp only [Functor.LaxMonoidal.comp_ε] at hunit
    simp only [comp_hom_f, Functor.LaxMonoidal.comp_ε, extendScalarsComp_hom_app_hom_f,
      extendScalars_ε_hom_f, extendScalars_map_hom_f]
    exact hunit
  tensor M N := hom_ext <| by
    have htensor := NatTrans.IsMonoidal.tensor
      (τ := (ModuleCat.extendScalarsComp f₁₂ f₂₃).hom) M.carrier N.carrier
    simp only [Functor.LaxMonoidal.comp_μ] at htensor
    simp only [comp_hom_f, Functor.LaxMonoidal.comp_μ, tensorHom_hom_f,
      extendScalarsComp_hom_app_hom_f, extendScalars_μ_hom_f, extendScalars_map_hom_f]
    exact htensor

end Comp

section Coherence

variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  {σ₁ : R₁ →+* R₁} {σ₂ : R₂ →+* R₂} {σ₃ : R₃ →+* R₃} {σ₄ : R₄ →+* R₄}
  (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₃₄ : R₃ →+* R₄)
  (h₁₂ : σ₂.comp f₁₂ = f₁₂.comp σ₁) (h₂₃ : σ₃.comp f₂₃ = f₂₃.comp σ₂)
  (h₃₄ : σ₄.comp f₃₄ = f₃₄.comp σ₃)

/-- Associativity coherence for `extendScalarsComp`. -/
@[reassoc]
theorem extendScalars_assoc :
    (extendScalarsComp (f₂₃.comp f₁₂) f₃₄
        (by rw [← RingHom.comp_assoc, h₂₃, RingHom.comp_assoc, h₁₂, ← RingHom.comp_assoc])
        h₃₄).hom ≫
      Functor.whiskerRight (extendScalarsComp f₁₂ f₂₃ h₁₂ h₂₃).hom _ =
        (extendScalarsComp f₁₂ (f₃₄.comp f₂₃) h₁₂
            (by rw [← RingHom.comp_assoc, h₃₄, RingHom.comp_assoc, h₂₃,
              ← RingHom.comp_assoc])).hom ≫
          Functor.whiskerLeft _ (extendScalarsComp f₂₃ f₃₄ h₂₃ h₃₄).hom ≫
            (Functor.associator _ _ _).inv := by
  refine NatTrans.ext (funext fun M ↦ hom_ext ?_)
  have hM := congrArg (·.app M.carrier) (ModuleCat.extendScalars_assoc f₁₂ f₂₃ f₃₄)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id, comp_hom_f, extendScalarsComp_hom_app_hom_f,
    extendScalars_map_hom_f] at hM ⊢
  exact hM

/-- Left unitality coherence for `extendScalarsComp`. -/
@[reassoc]
theorem extendScalars_id_comp :
    (extendScalarsComp (σ₁ := σ₁) (σ₂ := σ₁) (RingHom.id R₁) f₁₂ rfl h₁₂).hom ≫
        Functor.whiskerRight (extendScalarsId σ₁).hom _ ≫ (Functor.leftUnitor _).hom =
      𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ hom_ext ?_)
  have hM := congrArg (·.app M.carrier) (ModuleCat.extendScalars_id_comp f₁₂)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    NatTrans.id_app, comp_hom_f, id_hom_f, extendScalarsComp_hom_app_hom_f,
    extendScalarsId_hom_app_hom_f, extendScalars_map_hom_f] at hM ⊢
  exact hM

/-- Right unitality coherence for `extendScalarsComp`. -/
@[reassoc]
theorem extendScalars_comp_id :
    (extendScalarsComp (σ₂ := σ₂) (σ₃ := σ₂) f₁₂ (RingHom.id R₂) h₁₂ rfl).hom ≫
        Functor.whiskerLeft _ (extendScalarsId σ₂).hom ≫ (Functor.rightUnitor _).hom =
      𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ hom_ext ?_)
  have hM := congrArg (·.app M.carrier) (ModuleCat.extendScalars_comp_id f₁₂)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    NatTrans.id_app, comp_hom_f, id_hom_f, extendScalarsComp_hom_app_hom_f,
    extendScalarsId_hom_app_hom_f] at hM ⊢
  exact hM

end Coherence

end IdComp

section Subcategories

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : τ.comp f = f.comp σ)

instance (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] :
    Module.Finite S ((extendScalars f h).obj M).carrier :=
  ModuleCat.finite_extendScalars_obj f M.carrier

instance (M : FrobeniusModuleCat σ) [Module.Projective R M.carrier] :
    Module.Projective S ((extendScalars f h).obj M).carrier :=
  ModuleCat.projective_extendScalars_obj f M.carrier

instance (M : FrobeniusModuleCat σ) [Module.Free R M.carrier] :
    Module.Free S ((extendScalars f h).obj M).carrier := by
  let _ : Algebra R S := f.toAlgebra
  exact Module.Free.of_equiv
    (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M.carrier).symm.toLinearEquiv

/-- Scalar extension preserves finitely generated linearized Frobenius modules. -/
theorem isFinite_extendScalars :
    isFinite σ ≤ (isFinite τ).inverseImage (extendScalars f h) := fun M hM ↦ by
  have : Module.Finite R M.carrier := isFinite_iff.mp hM
  exact isFinite_iff.mpr inferInstance

/-- Scalar extension preserves finite projective linearized Frobenius modules. -/
theorem isFiniteProjective_extendScalars :
    isFiniteProjective σ ≤ (isFiniteProjective τ).inverseImage (extendScalars f h) :=
  fun M hM ↦ by
    have : Module.Finite R M.carrier := (isFiniteProjective_iff.mp hM).1
    have : Module.Projective R M.carrier := (isFiniteProjective_iff.mp hM).2
    exact isFiniteProjective_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Scalar extension preserves finite free linearized Frobenius modules. -/
theorem isFiniteFree_extendScalars :
    isFiniteFree σ ≤ (isFiniteFree τ).inverseImage (extendScalars f h) := fun M hM ↦ by
  have : Module.Finite R M.carrier := (isFiniteFree_iff.mp hM).1
  have : Module.Free R M.carrier := (isFiniteFree_iff.mp hM).2
  exact isFiniteFree_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Scalar extension restricted to finitely generated linearized Frobenius modules. -/
noncomputable abbrev extendScalarsFinite :
    (isFinite σ).FullSubcategory ⥤ (isFinite τ).FullSubcategory :=
  (isFinite τ).lift ((isFinite σ).ι ⋙ extendScalars f h) fun M ↦
    isFinite_extendScalars f h M.obj M.property

/-- Scalar extension restricted to finite projective linearized Frobenius modules. It is braided
monoidal. -/
noncomputable abbrev extendScalarsFiniteProjective :
    (isFiniteProjective σ).FullSubcategory ⥤ (isFiniteProjective τ).FullSubcategory :=
  (isFiniteProjective τ).lift ((isFiniteProjective σ).ι ⋙ extendScalars f h) fun M ↦
    isFiniteProjective_extendScalars f h M.obj M.property

/-- Scalar extension restricted to finite free linearized Frobenius modules. It is braided
monoidal. -/
noncomputable abbrev extendScalarsFiniteFree :
    (isFiniteFree σ).FullSubcategory ⥤ (isFiniteFree τ).FullSubcategory :=
  (isFiniteFree τ).lift ((isFiniteFree σ).ι ⋙ extendScalars f h) fun M ↦
    isFiniteFree_extendScalars f h M.obj M.property

end Subcategories

section Dual

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : τ.comp f = f.comp σ)

/-- The dual comparison `S ⊗_{R,f} M^∨ ≅ (S ⊗_{R,f} M)^∨` evaluates on pure tensors by
`(s ⊗ φ)(t ⊗ m) = s * t * f (φ m)`. -/
theorem extendScalars_mapRightDualIso_hom_tmul (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier]
    (s t : S) (φ : Module.Dual R M.carrier) (m : M.carrier) :
    (ε_ ((extendScalars f h).obj M) ((extendScalars f h).obj M)ᘁ).hom.f.hom
        ((((extendScalars f h).mapRightDualIso M).hom.hom.f.hom (s ⊗ₜ[R, f] φ)) ⊗ₜ[S]
          (t ⊗ₜ[R, f] m)) =
      s * t * f (φ m) := by
  let _ : Algebra R S := f.toAlgebra
  have hw := congrArg
    (fun (u : ((extendScalars f h).obj M.dual ⊗ (extendScalars f h).obj M) ⟶
        𝟙_ (FrobeniusModuleCat τ)) ↦
      u.hom.f.hom (TensorProduct.tmul S
        (M := ((extendScalars f h).obj M.dual).carrier) (N := ((extendScalars f h).obj M).carrier)
        (s ⊗ₜ[R, f] φ) (t ⊗ₜ[R, f] m)))
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := extendScalars f h) M)
  have hlhs :
      (((extendScalars f h).mapRightDualIso M).hom ▷ (extendScalars f h).obj M ≫
          ε_ ((extendScalars f h).obj M) ((extendScalars f h).obj M)ᘁ).hom.f.hom
        (TensorProduct.tmul S
          (M := ((extendScalars f h).obj M.dual).carrier) (N := ((extendScalars f h).obj M).carrier)
          (s ⊗ₜ[R, f] φ) (t ⊗ₜ[R, f] m)) =
      (ε_ ((extendScalars f h).obj M) ((extendScalars f h).obj M)ᘁ).hom.f.hom
        ((((extendScalars f h).mapRightDualIso M).hom.hom.f.hom (s ⊗ₜ[R, f] φ)) ⊗ₜ[S]
          (t ⊗ₜ[R, f] m)) := by
    simp only [comp_hom_f, whiskerRight_hom_f]
    rfl
  refine hlhs.symm.trans (hw.trans ?_)
  simp only [comp_hom_f, extendScalars_μ_hom_f, extendScalars_map_hom_f, extendScalars_η_hom_f]
  have hμ := ModuleCat.extendScalars_μ_tmul f M.dual.carrier M.carrier s t φ m
  refine (congrArg (fun y ↦ (Functor.OplaxMonoidal.η (ModuleCat.extendScalars f)).hom
      (((ModuleCat.extendScalars f).map (ε_ M Mᘁ).hom.f) y)) hμ).trans <|
    (congrArg (Functor.OplaxMonoidal.η (ModuleCat.extendScalars f)).hom
      (ModuleCat.ExtendScalars.map_tmul f (ε_ M Mᘁ).hom.f (s * t) _)).trans <|
    (congrArg (Functor.OplaxMonoidal.η (ModuleCat.extendScalars f)).hom
      (congrArg ((s * t) ⊗ₜ[R, f] ·) (evaluation_hom_f_tmul M φ m))).trans ?_
  rw [ModuleCat.extendScalars_η]
  exact (AlgebraTensorModule.rid_tmul (R := R) (A := S) (M := S) (φ m) (s * t)).trans
    (by rw [Algebra.smul_def, mul_comm]; rfl)

end Dual

end TauCeti.FrobeniusModuleCat
