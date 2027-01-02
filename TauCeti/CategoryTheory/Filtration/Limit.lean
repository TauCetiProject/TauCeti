/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Limit
public import TauCeti.CategoryTheory.Abelian.Tower.SixTerm
public import TauCeti.CategoryTheory.Filtration.Quotient
public import TauCeti.CategoryTheory.Limits.Replete
import TauCeti.CategoryTheory.Limits.Final
import TauCeti.CategoryTheory.Limits.HasLimits
import TauCeti.CategoryTheory.Limits.IsLimit

/-!
# Limits of filtered objects

A limit of filtered objects is computed on the underlying objects and on every step. Quotients do
not commute with limits, so neither the graded pieces nor completeness of the filtrations pass to
the limit in general. This file proves that they do for a tower `⋯ ⟶ H₂ ⟶ H₁ ⟶ H₀` of complete
decreasing filtrations whose graded pieces satisfy `lim¹ₙ gr^p Hₙ = 0` for every `p`, in a replete
abelian category with countable products.

The argument is as follows. Let `L^p` be the limit over `n` of the quotients `Hₙ / F^p`. By the
hypothesis on graded pieces, `L^{p+1} ⟶ L^p` is an epimorphism. As limits commute with limits, the
limit `H` of the tower is the limit of the `L^p`, so `H ⟶ L^p` is an epimorphism by repleteness. Its
kernel is the step `F^p H`, so `H / F^p = L^p`.

## Main results

* `CategoryTheory.FilteredObject.isLimitOfMapCone`: a cone of filtered objects is a limit if the
  underlying objects and the steps are limits.
* `CategoryTheory.FilteredObject.hasLimit`, `CategoryTheory.FilteredObject.preservesLimit_forget`
  and `CategoryTheory.FilteredObject.preservesLimit_stepFunctor`: limits of filtered objects exist
  when those of the underlying objects and of the steps do, and are computed by them.
* `CategoryTheory.FilteredObject.isLimitMapConeQuotient`: under the hypotheses above, the quotients
  `H / F^p` of the limit are the limits of the quotients `Hₙ / F^p`.
* `CategoryTheory.FilteredObject.isLimitMapConeGr`,
  `CategoryTheory.FilteredObject.isComplete_of_isLimit` and
  `CategoryTheory.FilteredObject.step_eq_top_of_isLimit`: when quotients commute with a limit,
  so do the graded pieces, and the limit of complete filtrations is complete; a step that is
  everything in all terms is everything in the limit.

## References

* J. M. Boardman, *Conditionally convergent spectral sequences*, Contemp. Math. 239 (1999), 49–84.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.FilteredObject

section Existence

variable {C I J : Type*} [Category* C] [Category* I] [Category* J]

/-- A cone of filtered objects is a limit cone if the underlying objects and the steps form limit
cones. -/
def isLimitOfMapCone {H : J ⥤ FilteredObject C I} {t : Cone H} (hX : IsLimit (forget.mapCone t))
    (hF : ∀ i, IsLimit ((stepFunctor C i).mapCone t)) : IsLimit t :=
  let a (s : Cone H) (i : I) : s.pt.filtration.obj i ⟶ t.pt.filtration.obj i :=
    (hF i).lift ((stepFunctor C i).mapCone s)
  let b (s : Cone H) : s.pt.X ⟶ t.pt.X := hX.lift (forget.mapCone s)
  have ha (s i j) : a s i ≫ (t.π.app j).natTrans.app i = (s.π.app j).natTrans.app i :=
    (hF i).fac ((stepFunctor C i).mapCone s) j
  have hb (s j) : b s ≫ (t.π.app j).hom = (s.π.app j).hom := hX.fac (forget.mapCone s) j
  have hab (s i) : a s i ≫ t.pt.stepι i = s.pt.stepι i ≫ b s := hX.hom_ext fun j ↦ by
    have ht : t.pt.stepι i ≫ (t.π.app j).hom = (t.π.app j).natTrans.app i ≫ (H.obj j).stepι i :=
      ((t.π.app j).natTrans_app_stepι i).symm
    have hs : (s.π.app j).natTrans.app i ≫ (H.obj j).stepι i = s.pt.stepι i ≫ (s.π.app j).hom :=
      (s.π.app j).natTrans_app_stepι i
    -- the leg at `j` of the cone of underlying objects is `(t.π.app j).hom`, by definition
    change (a s i ≫ t.pt.stepι i) ≫ (t.π.app j).hom = (s.pt.stepι i ≫ b s) ≫ (t.π.app j).hom
    rw [Category.assoc, Category.assoc, hb, ht, reassoc_of% ha s i j, hs]
  { lift s := homMk (b s) (a s) fun i ↦ by
      simpa only [filtration_ι_app] using hab s i
    fac s j := hom_ext (hb s j)
    uniq s m hm := hom_ext (hX.uniq (forget.mapCone s) m.hom fun j ↦
      congrArg Hom.hom (hm j)) }

variable (H : J ⥤ FilteredObject C I) [HasLimit (H ⋙ forget)]
  [∀ i, HasLimit (H ⋙ stepFunctor C i)]

private instance (i : I) (j : J) : Mono ((Functor.whiskerLeft H (stepFunctorι C i)).app j) :=
  inferInstanceAs (Mono ((H.obj j).stepι i))

/-- The limit of a diagram of filtered objects: its steps are the limits of the steps. -/
private def limitCone : Cone H where
  pt :=
    { X := limit (H ⋙ forget)
      filtration.toMonoOver :=
        { obj i := MonoOver.mk (limMap (Functor.whiskerLeft H (stepFunctorι C i)))
          map {i i'} f := MonoOver.homMk (limMap (Functor.whiskerLeft H (stepFunctorMap C f)))
            ((limMap_comp_limMap _ _).trans (congrArg (fun α ↦ limMap (Functor.whiskerLeft H α))
              (stepFunctorMap_ι f))) } }
  π :=
    { app j := homMk (limit.π (H ⋙ forget) j) (fun i ↦ limit.π (H ⋙ stepFunctor C i) j)
        fun i ↦ by
          rw [filtration_ι_app]
          exact (limMap_π (Functor.whiskerLeft H (stepFunctorι C i)) j).symm
      naturality j j' f := hom_ext
        ((Category.id_comp _).trans (limit.w (H ⋙ forget) f).symm) }

/-- The underlying object of `limitCone H` is the limit of the underlying objects. -/
private def isLimitForgetMapConeLimitCone : IsLimit (forget.mapCone (limitCone H)) :=
  (limit.isLimit (H ⋙ forget)).ofIsoLimit (Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm)

/-- The steps of `limitCone H` are the limits of the steps. -/
private def isLimitStepMapConeLimitCone (i : I) :
    IsLimit ((stepFunctor C i).mapCone (limitCone H)) :=
  (limit.isLimit (H ⋙ stepFunctor C i)).ofIsoLimit
    (Cone.ext (Iso.refl _) fun j ↦ (Category.id_comp (limit.π (H ⋙ stepFunctor C i) j)).symm)

/-- `limitCone H` is a limit cone. -/
private def isLimitLimitCone : IsLimit (limitCone H) :=
  isLimitOfMapCone (isLimitForgetMapConeLimitCone H) (isLimitStepMapConeLimitCone H)

/-- **Limits of filtered objects.** A diagram of filtered objects has a limit if the diagrams of the
underlying objects and of the steps do. -/
instance hasLimit : HasLimit H := ⟨⟨⟨_, isLimitLimitCone H⟩⟩⟩

/-- The underlying object of a limit of filtered objects is the limit of the underlying objects. -/
instance preservesLimit_forget : PreservesLimit H forget :=
  preservesLimit_of_preserves_limit_cone (isLimitLimitCone H) (isLimitForgetMapConeLimitCone H)

/-- The steps of a limit of filtered objects are the limits of the steps. -/
instance preservesLimit_stepFunctor (i : I) : PreservesLimit H (stepFunctor C i) :=
  preservesLimit_of_preserves_limit_cone (isLimitLimitCone H) (isLimitStepMapConeLimitCone H i)

end Existence

section General

variable {C I J : Type*} [Category* C] [Category* I] [Category* J]
  {H : J ⥤ FilteredObject C I} {t : Cone H}

/-- **A limit of complete filtrations is complete** if its quotients `X / F_i` are the limits of
the quotients of the terms. -/
theorem isComplete_of_isLimit [HasZeroMorphisms C] [HasCokernels C]
    (hX : IsLimit (forget.mapCone t))
    (hQ : ∀ i, IsLimit ((quotientDiagramFunctor C I ⋙ (evaluation I C).obj i).mapCone t))
    (hH : ∀ j, (H.obj j).IsComplete) : t.pt.IsComplete :=
  .mk <| IsLimit.interchange (G := H ⋙ quotientDiagramFunctor C I) (X := H ⋙ forget)
    (Functor.whiskerLeft H (quotientDiagramFunctorπ C I)) (fun j ↦ (hH j).isLimit) hX
    (d := (quotientDiagramFunctor C I).mapCone t) hQ
    t.pt.quotientCone.π fun _ _ ↦ cokernel.π_desc _ _ _

/-- If all terms of a limit of filtered objects have the step `F_i` equal to the whole object, so
does the limit. -/
theorem step_eq_top_of_isLimit {i : I} (hX : IsLimit (forget.mapCone t))
    (hi : IsLimit ((stepFunctor C i).mapCone t)) (h : ∀ j, (H.obj j).step i = ⊤) :
    t.pt.step i = ⊤ := by
  have (j : J) : IsIso ((Functor.whiskerLeft H (stepFunctorι C i)).app j) :=
    ((H.obj j).step_eq_top_iff i).1 (h j)
  have : IsIso (Functor.whiskerLeft H (stepFunctorι C i)) := NatIso.isIso_of_isIso_app _
  have heq : (hi.conePointsIsoOfNatIso hX (asIso (Functor.whiskerLeft H (stepFunctorι C i)))).hom =
      t.pt.stepι i := hX.hom_ext fun j ↦ by
    rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
    exact (t.π.app j).natTrans_app_stepι i
  rw [step_eq_top_iff, ← heq]
  exact Iso.isIso_hom _

end General

section Graded

variable {C J : Type*} [Category* C] [Abelian C] [Category* J]
  {H : J ⥤ FilteredObject C ℤᵒᵖ} {t : Cone H}

/-- The graded piece `gr^p` of a limit of filtered objects is the limit of the graded pieces if
`X / F^{p+1}` and `X / F^p` are the limits of the corresponding quotients of the terms. -/
def isLimitMapConeGr (p : ℤ)
    (h₁ : IsLimit ((quotientDiagramFunctor C ℤᵒᵖ ⋙ (evaluation _ C).obj (op (p + 1))).mapCone t))
    (h₀ : IsLimit ((quotientDiagramFunctor C ℤᵒᵖ ⋙ (evaluation _ C).obj (op p)).mapCone t)) :
    IsLimit ((gr p).mapCone t) :=
  have hS := shortExact_quotientShortComplex C p
  have := hS.mono_f
  hS.exact.isLimitMapCone h₁ h₀

end Graded

section Tower

variable {C : Type*} [Category* C] [Abelian C] [HasCountableProducts C]

/-- If the graded pieces `gr^a` of a tower of filtered objects have `lim¹ = 0`, the limits `L^p` of
the quotients by `F^p` have an epimorphic transition `L^{a+1} ⟶ L^a`. -/
private lemma epi_limit_quotientDiagramFunctor_map [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
    {H : ℕᵒᵖ ⥤ FilteredObject C ℤᵒᵖ} {a b : ℤ} (hab : a + 1 = b)
    (hgr : IsZero (H ⋙ gr a).towerLimOne) :
    Epi ((limit (H ⋙ quotientDiagramFunctor C ℤᵒᵖ)).map (homOfLE (show a ≤ b by lia)).op) := by
  subst hab
  let G := H ⋙ quotientDiagramFunctor C ℤᵒᵖ
  have hL (p : ℤᵒᵖ) : IsLimit (((evaluation _ C).obj p).mapCone (limit.cone G)) :=
    isLimitOfPreserves _ (limit.isLimit G)
  have hS := (shortExact_quotientShortComplex C a).map_of_exact
    ((Functor.whiskeringLeft _ _ C).obj H)
  have heq : (limit G).map (homOfLE (show a ≤ a + 1 by lia)).op =
      (hL (op a)).map (((evaluation _ C).obj (op (a + 1))).mapCone (limit.cone G))
        (Functor.whiskerLeft G ((evaluation _ C).map (homOfLE (show a ≤ a + 1 by lia)).op)) :=
    (hL (op a)).hom_ext fun n ↦ by
      rw [IsLimit.map_π]
      exact (limit.π G n).naturality _
  rw [heq]
  exact hS.epi_isLimitMap_of_isZero_towerLimOne hgr (hL (op (a + 1))) (hL (op a))

variable [TauCeti.IsReplete C] {H : ℕᵒᵖ ⥤ FilteredObject C ℤᵒᵖ} {t : Cone H}

/-- **Quotients commute with limits of towers of complete filtrations.** Let `H` be a tower of
complete decreasingly filtered objects such that the graded pieces `gr^p` have `lim¹ = 0` for every
`p`, and let `t` be a cone over `H` which is a limit on the underlying objects and on every step.
Then `t.pt.X / F^p` is the limit of the quotients of the terms by `F^p`. -/
def isLimitMapConeQuotient (hX : IsLimit (forget.mapCone t))
    (hF : ∀ p, IsLimit ((stepFunctor C p).mapCone t)) (hH : ∀ n, (H.obj n).IsComplete)
    (hgr : ∀ p, IsZero (H ⋙ gr p).towerLimOne) (p : ℤᵒᵖ) :
    IsLimit ((quotientDiagramFunctor C ℤᵒᵖ ⋙ (evaluation _ C).obj p).mapCone t) := by
  have := Functor.hasLimitsOfShape_nat_op C
  -- `L p` is the limit over `n` of the quotients `Xₙ / F^p`
  let G := H ⋙ quotientDiagramFunctor C ℤᵒᵖ
  let L := limit G
  have hL (p : ℤᵒᵖ) : IsLimit (((evaluation _ C).obj p).mapCone (limit.cone G)) :=
    isLimitOfPreserves _ (limit.isLimit G)
  -- the comparison `X ⟶ L`
  let u : Cone G := (Cone.postcompose (Functor.whiskerLeft H (quotientDiagramFunctorπ C ℤᵒᵖ))).obj
    ((forget ⋙ Functor.const ℤᵒᵖ).mapCone t)
  let ρ : (Functor.const ℤᵒᵖ).obj t.pt.X ⟶ L := limit.lift G u
  have hρ (n : ℕᵒᵖ) (p : ℤᵒᵖ) : ρ.app p ≫ (limit.π G n).app p =
      (t.π.app n).hom ≫ cokernel.π ((H.obj n).stepι p) :=
    NatTrans.congr_app (limit.lift_π u n) p
  have hX' : IsLimit (Cone.mk t.pt.X ρ) :=
    IsLimit.interchange (G := G) (X := H ⋙ forget)
      (Functor.whiskerLeft H (quotientDiagramFunctorπ C ℤᵒᵖ)) (fun j ↦ (hH j).isLimit) hX hL ρ hρ
  -- it is an epimorphism at every `p`, by repleteness applied to the tower of the `L (p + n)`
  have hρepi (p : ℤ) : Epi (ρ.app (op p)) := by
    have h : Epi (ρ.app (op (p + (0 : ℕ)))) :=
      TauCeti.IsReplete.epi_π_app_zero (fun n ↦
          epi_limit_quotientDiagramFunctor_map (a := p + n) (b := p + (n + 1 : ℕ)) (by lia) (hgr _))
        (hX'.whiskerOfCofinal ⟨fun n : ℕ ↦ p + n, fun _ _ h ↦ by dsimp; lia⟩
          fun q ↦ ⟨(q - p).toNat, show q ≤ p + ((q - p).toNat : ℤ) by lia⟩)
    have h0 : p + ((0 : ℕ) : ℤ) = p := by simp
    rwa [h0] at h
  refine (shortExact_stepShortComplex C p).isLimitMapCone (hF p) hX (hL p) ?_
  have heq : (stepShortComplex C p).g.app t.pt ≫
      (hL p).lift ((stepShortComplex C p).X₃.mapCone t) = ρ.app p := (hL p).hom_ext fun n ↦ by
    have h := (hL p).fac ((stepShortComplex C p).X₃.mapCone t) n
    exact (Category.assoc _ _ _).trans ((congrArg (cokernel.π (t.pt.stepι p) ≫ ·) h).trans
      ((cokernel.π_desc _ _ _).trans (hρ n p).symm))
  rw [heq]
  exact hρepi p.unop

end Tower

end CategoryTheory.FilteredObject
