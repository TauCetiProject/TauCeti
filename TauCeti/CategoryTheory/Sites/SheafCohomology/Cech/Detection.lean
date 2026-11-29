/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero

import Mathlib.Algebra.Homology.ShortComplex.Ab
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Leray

/-!
# Detecting cohomology classes by a Čech cover

If the first Čech cohomology of a sheaf vanishes, a degree-one derived class that
restricts to zero on a cover of the terminal object is zero. The argument
corrects the local primitives of a resolution cocycle by a Čech coboundary.
In higher degrees, vanishing of the lower cohomology groups on the intersections
allows dimension shifting in both Čech and sheaf cohomology.

See Stacks Project, Theorem 59.22.4 (tag 03P2), for the affine acyclicity argument
that uses this detection criterion.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

namespace TauCeti.CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)

private abbrev cech (F : Sheaf J AddCommGrpCat.{v}) := (cechComplexFunctor U).obj F.obj

omit [HasSheafify J AddCommGrpCat.{v}] in
private theorem augmentation₀_naturality {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    cechAugmentation₀ U hT F.obj ≫ ((cechComplexFunctor U).map f.hom).f 0 =
      f.hom.app (op T) ≫ cechAugmentation₀ U hT G.obj := by
  apply Pi.hom_ext
  intro a
  exact (Category.assoc _ _ _).trans <|
    (_ ≫= cechComplexFunctor_map_f_π U F.obj f.hom 0 a).trans <|
    (cechAugmentation₀_comp_π_assoc U hT F.obj a _).trans <|
    (f.hom.naturality _).trans <| (_ ≫= (cechAugmentation₀_comp_π U hT G.obj a).symm).trans
      (Category.assoc _ _ _).symm

private def intPoint {G : AddCommGrpCat.{v}} (g : G) :
    AddCommGrpCat.of (ULift.{v} ℤ) ⟶ G :=
  AddCommGrpCat.ofHom ((zmultiplesHom _ g).comp AddEquiv.ulift.toAddMonoidHom)

@[simp]
private lemma intPoint_apply_one {G : AddCommGrpCat.{v}} (g : G) :
    intPoint g (ULift.up 1) = g :=
  one_zsmul g

omit [HasSheafify J AddCommGrpCat.{v}] in
private theorem cechExactAt_one_lift
    {F : Sheaf J AddCommGrpCat.{v}} (h : (cech U F).ExactAt 1)
    (x : (cech U F).X 1) (hx : (cech U F).d 1 2 x = 0) :
    ∃ y : (cech U F).X 0, (cech U F).d 0 1 y = x := by
  have hshort := (HomologicalComplex.exactAt_iff' (cech U F) 0 1 2 (by simp) (by simp)).mp h
  exact (ShortComplex.ab_exact_iff_function_exact _).mp hshort x |>.mp hx

omit [HasSheafify J AddCommGrpCat.{v}] in
private theorem exists_global_of_cech_zero
    (hU : J.CoversTop U) (F : Sheaf J AddCommGrpCat.{v}) (x : (cech U F).X 0)
    (hx : (cech U F).d 0 1 x = 0) :
    ∃ s : F.obj.obj (op T), cechAugmentation₀ U hT F.obj s = x := by
  obtain ⟨L⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U hT F.obj).mp
    (quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU F)
  have hq : intPoint x ≫ (cech U F).d 0 1 = 0 := by
    apply ConcreteCategory.hom_ext
    intro n
    -- The map from the free cyclic group sends `n` to the corresponding multiple of `x`.
    change (cech U F).d 0 1 (n.down • x) = 0
    rw [map_zsmul, hx, zsmul_zero]
  let q := KernelFork.ofι (intPoint x) hq
  refine ⟨L.lift q (ULift.up 1), ?_⟩
  exact (ConcreteCategory.congr_hom (Fork.IsLimit.lift_ι (t := q) L) (ULift.up 1)).trans
    (intPoint_apply_one x)

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- Local primitives of a resolution cocycle give a primitive in degree-zero Čech cochains. -/
private theorem exists_local_cech_primitive
    {F : Sheaf J AddCommGrpCat.{v}} (R : InjectiveResolution F)
    (s : (R.cocomplex.X 1).obj.obj (op T))
    (hs : (R.cocomplex.d 1 2).hom.app (op T) s = 0)
    (hx : ∀ i, (F.cohomologyPresheaf 1).map (hT.from (U i)).op
      (Sheaf.H'.resolutionClass (R.ι.f 0) R.ι_f_zero_comp_complex_d
        R.exact₀ R.cocomplex_exactAt_succ T s hs) = 0) :
    ∃ c : (cech U (R.cocomplex.X 0)).X 0,
      ((cechComplexFunctor U).map (R.cocomplex.d 0 1).hom).f 0 c =
        cechAugmentation₀ U hT (R.cocomplex.X 1).obj s := by
  let I₀ := R.cocomplex.X 0
  let I₁ := R.cocomplex.X 1
  let d := R.cocomplex.d 0 1
  let C₀ := cech U I₀
  let β := (cechComplexFunctor U).map d.hom
  have hA (W : C) (j k : ℕ) : Subsingleton ((R.cocomplex.X j).H' (k + 1) W) :=
    Abelian.Ext.subsingleton_of_injective _ (R.cocomplex.X j) k
  have hlocal (a : Fin 1 → ι) : ∃ b : I₀.obj.obj (op (∏ᶜ fun j ↦ U (a j))),
      d.hom.app (op (∏ᶜ fun j ↦ U (a j))) b =
        I₁.obj.map (hT.from (∏ᶜ fun j ↦ U (a j))).op s := by
    let V := ∏ᶜ fun j ↦ U (a j)
    let p : V ⟶ U (a 0) := Pi.π _ 0
    have hp : p ≫ hT.from (U (a 0)) = hT.from V := hT.hom_ext _ _
    have ex := congrArg ((F.cohomologyPresheaf 1).map p.op) (hx (a 0))
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hp] at ex
    rw [Sheaf.H'.cohomologyPresheaf_map_resolutionClass] at ex
    exact (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R.ι.f 0)
      R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ V (hA V) _ _).mp ex
  choose b hb using hlocal
  let c : C₀.X 0 := Pi.lift (fun i ↦ intPoint (b i)) (ULift.up 1)
  refine ⟨c, ?_⟩
  apply Concrete.limit_ext
  rintro ⟨i⟩
  let V := ∏ᶜ fun j ↦ U (i j)
  let π (G : Sheaf J AddCommGrpCat.{v}) :
      (cech U G).X 0 ⟶ G.obj.obj (op V) := Pi.π _ i
  have hβ : π I₁ (β.f 0 c) = d.hom.app (op V) (π I₀ c) :=
    ConcreteCategory.congr_hom (cechComplexFunctor_map_f_π U I₀.obj d.hom 0 i) c
  have hi : π I₀ c = b i :=
    (ConcreteCategory.congr_hom (Pi.lift_comp_π (fun i ↦ intPoint (b i)) i)
      (ULift.up 1)).trans (intPoint_apply_one (b i))
  have haug : π I₁ (cechAugmentation₀ U hT I₁.obj s) = I₁.obj.map (hT.from V).op s :=
    ConcreteCategory.congr_hom (cechAugmentation₀_comp_π U hT I₁.obj i) s
  exact hβ.trans ((congrArg _ hi).trans ((hb i).trans haug.symm))

/-- If the first Čech cohomology vanishes, restrictions to a covering family
detect zero in degree-one sheaf cohomology. -/
theorem cohomologyPresheaf_one_eq_zero_of_cechExactAt
    (hU : J.CoversTop U) {F : Sheaf J AddCommGrpCat.{v}} (R : InjectiveResolution F)
    (h : ((cechComplexFunctor U).obj F.obj).ExactAt 1)
    (x : (F.cohomologyPresheaf 1).obj (op T))
    (hx : ∀ i, (F.cohomologyPresheaf 1).map (hT.from (U i)).op x = 0) :
    x = 0 := by
  let I₀ := R.cocomplex.X 0
  let I₁ := R.cocomplex.X 1
  let a := R.ι.f 0
  let d := R.cocomplex.d 0 1
  let C₀ := cech U I₀
  let CF := cech U F
  let α := (cechComplexFunctor U).map a.hom
  let β := (cechComplexFunctor U).map d.hom
  have hA (W : C) (j k : ℕ) : Subsingleton ((R.cocomplex.X j).H' (k + 1) W) :=
    Abelian.Ext.subsingleton_of_injective _ (R.cocomplex.X j) k
  obtain ⟨s, hs, rfl⟩ := Sheaf.H'.resolutionClass_surjective (R.ι.f 0)
    R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ T (hA T) x
  obtain ⟨c, hc⟩ := exists_local_cech_primitive U hT R s hs hx
  have hzero : β.f 1 (C₀.d 0 1 c) = 0 := by
    have hz := ConcreteCategory.congr_hom (cechAugmentation₀_comp_d U hT I₁.obj) s
    exact (β.comm_apply 0 1 c).symm.trans ((congrArg _ hc).trans hz)
  let E (n : ℕ) := sheafToPresheaf J AddCommGrpCat.{v} ⋙ cechComplexFunctor U ⋙
    HomologicalComplex.eval AddCommGrpCat.{v} (ComplexShape.up ℕ) n
  let S := ShortComplex.mk a d R.ι_f_zero_comp_complex_d
  have hS : (S.map (E 1)).Exact :=
    R.exact₀.map_of_mono_of_preservesKernel (E 1) inferInstance inferInstance
  obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff_function_exact _).mp hS _ |>.mp hzero
  -- Evaluation of the mapped exact sequence gives the degree-one Čech maps.
  change α.f 1 w = C₀.d 0 1 c at hw
  have hmono : Mono (α.f 2) := (E 2).map_mono (f := a)
  have hw' : CF.d 1 2 w = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (α.f 2)).mp hmono
    rw [map_zero]
    have hw'' : C₀.d 1 2 (α.f 1 w) = α.f 2 (CF.d 1 2 w) := α.comm_apply 1 2 w
    rw [← hw'', hw]
    exact ConcreteCategory.congr_hom (C₀.d_comp_d 0 1 2) c
  obtain ⟨z, hz⟩ := cechExactAt_one_lift U h w hw'
  have hcz : C₀.d 0 1 (c - α.f 0 z) = 0 := by
    have hz' : C₀.d 0 1 (α.f 0 z) = α.f 1 (CF.d 0 1 z) := α.comm_apply 0 1 z
    rw [map_sub, hz', hz, hw, sub_self]
  obtain ⟨t, ht⟩ := exists_global_of_cech_zero U hT hU I₀ _ hcz
  have htd := ConcreteCategory.congr_hom (augmentation₀_naturality U hT d) t
  simp only [ConcreteCategory.comp_apply] at htd
  have hαβ : β.f 0 (α.f 0 z) = 0 :=
    ConcreteCategory.congr_hom (S.map (E 0)).zero z
  rw [ht, map_sub, hc, hαβ, sub_zero] at htd
  obtain ⟨L⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U hT I₁.obj).mp
    (quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU I₁)
  have hMono : Mono (cechAugmentation₀ U hT I₁.obj) := mono_of_isLimit_fork L
  have hdt : d.hom.app (op T) t = s :=
    (AddCommGrpCat.mono_iff_injective _).mp hMono htd.symm
  exact (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R.ι.f 0) R.ι_f_zero_comp_complex_d
    R.exact₀ R.cocomplex_exactAt_succ T (hA T) s hs).mpr ⟨t, hdt⟩

section Higher

open Abelian

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

omit [HasFiniteProducts C] in
private theorem injectiveCokernel_restrict_eq_zero
    {F : Sheaf J AddCommGrpCat.{v}} {W : C} (f : W ⟶ T) (n : ℕ)
    (y : (cokernel (Injective.ι F)).H' (n + 1) T)
    (hy : (F.cohomologyPresheaf (n + 2)).map f.op
      (y.comp (injectiveCokernelSequence_shortExact F).extClass rfl) = 0) :
    ((cokernel (Injective.ι F)).cohomologyPresheaf (n + 1)).map f.op y = 0 := by
  let Q := cokernel (Injective.ι F)
  let hS := injectiveCokernelSequence_shortExact F
  let Z := (freeYonedaSheafFunctor J).obj W
  let a := Ext.mk₀ ((freeYonedaSheafFunctor J).map f)
  have heq := F.cohomologyPresheaf_map_apply f (n + 2) (y.comp hS.extClass rfl)
  have hcomp : (a.comp y (zero_add (n + 1))).comp hS.extClass rfl = 0 :=
    (Ext.comp_assoc a y hS.extClass (zero_add (n + 1)) rfl (by omega)).trans (heq.symm.trans hy)
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ Z hS _ rfl hcomp
  have : Subsingleton (Ext Z (Injective.under F) (n + 1)) :=
    Ext.subsingleton_of_injective _ _ _
  exact (Q.cohomologyPresheaf_map_apply f (n + 1) y).trans <| hz.symm.trans <| by
    rw [Subsingleton.elim z 0, Ext.zero_comp]
    rfl

private theorem cechCokernel_exactAt
    {F : Sheaf J AddCommGrpCat.{v}} (n : ℕ)
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι),
      Subsingleton (F.H' 1 (∏ᶜ fun j ↦ U (a j))))
    (h : (cech U F).ExactAt (n + 2)) :
    (cech U (cokernel (Injective.ι F))).ExactAt (n + 1) := by
  let hS := cechInjectiveCokernelSequence_shortExact U hF
  have hI : IsZero ((cech U (Injective.under F)).homology (n + 1)) :=
    (exactAt_cechComplexFunctor_obj_obj_of_injective U (Injective.under F) n).isZero_homology
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    ((hS.homology_exact₃ (n + 1) (n + 2) rfl).isZero_X₂
      (hI.eq_of_src _ _) (h.isZero_homology.eq_of_tgt _ _))

/-- If lower positive cohomology vanishes on the intersections of a cover and the
degree-`n + 1` Čech cohomology vanishes, a degree-`n + 1` derived cohomology class
that restricts to zero on the cover is zero. -/
theorem cohomologyPresheaf_eq_zero_of_cechExactAt
    (hU : J.CoversTop U) (n : ℕ) {F : Sheaf J AddCommGrpCat.{v}}
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ), k < n →
      Subsingleton (F.H' (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (h : ((cechComplexFunctor U).obj F.obj).ExactAt (n + 1))
    (x : (F.cohomologyPresheaf (n + 1)).obj (op T))
    (hx : ∀ i, (F.cohomologyPresheaf (n + 1)).map (hT.from (U i)).op x = 0) :
    x = 0 := by
  induction n generalizing F with
  | zero =>
    exact cohomologyPresheaf_one_eq_zero_of_cechExactAt U hT hU
      (injectiveResolution F) h x hx
  | succ n ih =>
    let hS := injectiveCokernelSequence_shortExact F
    let Q := cokernel (Injective.ι F)
    let Z := (freeYonedaSheafFunctor J).obj T
    have : Subsingleton (Ext Z (Injective.under F) (n + 2)) :=
      Ext.subsingleton_of_injective _ _ _
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ Z hS x (Subsingleton.elim _ 0) rfl
    have hQ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ) (hk : k < n) :
        Subsingleton (Q.H' (k + 1) (∏ᶜ fun j ↦ U (a j))) :=
      Sheaf.H'.subsingleton_X₃ hS _ (k + 1)
        (Ext.subsingleton_of_injective _ _ _) (hF m a (k + 1) (by omega))
    have hyzero : y = 0 := ih hQ
      (cechCokernel_exactAt U n (fun m a ↦ hF m a 0 (by omega)) h) y
      (fun i ↦ injectiveCokernel_restrict_eq_zero (hT.from (U i)) n y
        ((congrArg (fun t : F.H' (n + 2) T ↦
          (F.cohomologyPresheaf (n + 2)).map (hT.from (U i)).op t) hy).trans (hx i)))
    exact hy.symm.trans (by rw [hyzero, Ext.zero_comp]; rfl)

end Higher

end TauCeti.CategoryTheory
