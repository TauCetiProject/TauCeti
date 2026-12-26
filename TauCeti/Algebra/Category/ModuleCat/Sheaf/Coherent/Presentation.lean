/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Relations
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
import TauCeti.Algebra.Category.ModuleCat.Kernels
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Finsupp.LinearCombination.Ker
import TauCeti.Topology.Sets.OpenCover
import TauCeti.Topology.Sheaves.Over
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# Kernels of maps from finite free modules and relations between germs

Let `R` be a sheaf of commutative rings on a topological space and let `M` be a sheaf of
`R`-modules. Sections `s i` of `M` over an open `U`, indexed by a finite type `I`, are the same
thing as a map `Rᴵ ⟶ M` over `U`, and the sections of its kernel are the relations between the
`s i`. This file shows that finitely many sections generate the kernel exactly when their germs
span the relations between the germs of the `s i` at every point
(`TauCeti.SheafOfModules.germRelations`). This translates the usual definitions by maps from free
modules into statements about germs, from which the behaviour of finite presentation in exact
sequences follows by linear algebra in the stalks.

## Main results

* `SheafOfModules.finitePresentation_stalk`: the stalks of a sheaf of modules of finite
  presentation are finitely presented modules.
* `SheafOfModules.hasFiniteTypeRelations_iff_forall_isFiniteType_kernel`: the relations between
  finitely many sections of `M` are of finite type (`SheafOfModules.HasFiniteTypeRelations`) if and
  only if the kernel of every map `Rᴵ ⟶ M` over an open, with `I` finite, is of finite type.
* `SheafOfModules.isFinitePresentation_iff_exists_span_eq_germRelations`: `M` is of finite
  presentation if and only if near every point it has finitely many sections whose germs span the
  stalks, and finitely many relations between them whose germs span the relations between the germs.
* `SheafOfModules.IsFinitePresentation.of_exact_of_epi`,
  `SheafOfModules.IsFinitePresentation.of_exact_of_mono_of_epi`: the quotient of a sheaf of modules
  of finite presentation by the image of one of finite type is of finite presentation, and so is an
  extension of sheaves of modules of finite presentation.
* `SheafOfModules.isFinitePresentation_cokernel`,
  `TauCeti.SheafOfModules.isClosedUnderCokernels_isFinitePresentation`,
  `TauCeti.SheafOfModules.isClosedUnderExtensions_isFinitePresentation`: the same statements as
  instances for cokernels and as closure properties.
* `SheafOfModules.finitePresentation_stalk`: the stalks of a sheaf of modules of finite
  presentation are finitely presented.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. 61 (1955), §§12–13.
* [Stacks Project, Tag 01BU](https://stacks.math.columbia.edu/tag/01BU).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

open PresheafOfModules (stalkMapCommRing stalkMapCommRing_germ)

open TauCeti.SheafOfModules

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} {U : Opens X}

section Kernel

variable {I : Type u} [Fintype I]

/-- A section of `R` over `Y.left`, as a scalar for sections over `Y` of sheaves of modules over
`U`. The ring of these scalars is `R(Y.left)` by definition of the restriction of a sheaf to `U`, so
this is the identity; it only records the type in which the scalar multiplication is found. -/
private abbrev overScalar (Y : Over U) (a : R.obj.obj (op Y.left)) :
    ((TauCeti.SheafOfModules.ringCatSheaf R).over U).obj.obj (op Y) :=
  a

/-- The section `∑ k, a k • e k` of the free module `Rᴵ` over `Y`, where the `e k` are its
standard sections. -/
private noncomputable def freeComb (Y : Over U) (a : I → R.obj.obj (op Y.left)) :
    (free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) I).val.obj (op Y) :=
  ∑ k, overScalar Y (a k) •
    (freeSection (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) k).eval (op Y)

/-- Every section of `Rᴵ` is a combination of the standard sections, in a unique way. -/
private theorem freeComb_bijective (Y : Over U) :
    Function.Bijective (freeComb (R := R) (I := I) Y) := by
  constructor
  · let b := TauCeti.SheafOfModules.freeBasis (R := R.over U) I (op Y)
    have h (a : I → R.obj.obj (op Y.left)) : b.equivFun.symm a = freeComb Y a :=
      (b.equivFun_symm_apply a).trans (Finset.sum_congr rfl fun k _ ↦
        congrArg _ (TauCeti.SheafOfModules.freeBasis_apply I (op Y) k))
    exact fun a₁ a₂ ha ↦ b.equivFun.symm.injective ((h a₁).trans (ha.trans (h a₂).symm))
  · intro c
    obtain ⟨a, ha⟩ := TauCeti.SheafOfModules.exists_eq_sum_smul_freeSection c
    exact ⟨a, ha.symm⟩

/-- Restriction of a combination of the standard sections restricts its coefficients. -/
private theorem map_freeComb {Y Z : Over U} (f : Z ⟶ Y) (a : I → R.obj.obj (op Y.left)) :
    (free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) I).val.map f.op (freeComb Y a) =
      freeComb Z fun k ↦ R.obj.map f.left.op (a k) := by
  refine (map_sum ((free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) I).val.map
    f.op).hom _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact (PresheafOfModules.map_smul _ _ _ _).trans (congrArg _ ((freeSection k).property f.op))

/-- A combination of combinations of the standard sections. -/
private theorem sum_smul_freeComb {J : Type*} [Fintype J] (Y : Over U)
    (d : J → R.obj.obj (op Y.left)) (r : J → I → R.obj.obj (op Y.left)) :
    ∑ j, overScalar Y (d j) • freeComb Y (r j) = freeComb Y fun k ↦ ∑ j, d j * r j k := by
  have h {S E : Type u} [Ring S] [AddCommGroup E] [Module S E] (d : J → S) (r : J → I → S)
      (e : I → E) : ∑ j, d j • ∑ k, r j k • e k = ∑ k, (∑ j, d j * r j k) • e k := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  exact h (S := ((TauCeti.SheafOfModules.ringCatSheaf R).over U).obj.obj (op Y))
    (E := (free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) I).val.obj (op Y)) d r _

variable (s : I → M.val.obj (op U))

variable (M) in
/-- The morphism `Rᴵ ⟶ M` over `U` sending the `k`-th standard section to `s k`. -/
private noncomputable abbrev overFreeHom :
    free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) I ⟶ M.over U :=
  (M.over U).freeHomEquiv.symm fun k ↦ (M.overSectionsEquiv U).symm (s k)

/-- The morphism `Rᴵ ⟶ M` given by the sections `s k` sends `∑ k, a k • e k` to `∑ k, a k • s k`. -/
private theorem overFreeHom_freeComb (Y : Over U) (a : I → R.obj.obj (op Y.left)) :
    (M.overFreeHom s).val.app (op Y) (freeComb Y a) =
      (∑ k, a k • M.val.map Y.hom.op (s k) : M.val.obj (op Y.left)) := by
  refine (TauCeti.SheafOfModules.freeHomEquiv_symm_val_app_sum_smul _ _ _).trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun m : M.val.obj (op Y.left) ↦ a k • m)
    (M.overSectionsEquiv_symm_apply_eval U (s k) Y)

/-- A section `∑ k, a k • e k` of `Rᴵ` lies in the kernel of `Rᴵ ⟶ M` if and only if the germs of
the `a k` at every point are a relation between the germs of the `s k`. -/
private theorem exists_kernel_ι_eq_iff (Y : Over U) (a : I → R.obj.obj (op Y.left)) :
    (∃ z, (kernel.ι (M.overFreeHom s)).val.app (op Y) z = freeComb Y a) ↔
      ∀ y (hy : y ∈ Y.left),
        (fun k ↦ germ R.obj Y.left y hy (a k)) ∈ germRelations s y (Y.hom.le hy) := by
  let E := evaluation ((TauCeti.SheafOfModules.ringCatSheaf R).over U) (op Y)
  -- `SheafOfModules.evaluation` is this composite of additive functors by definition
  have : E.PreservesZeroMorphisms :=
    inferInstanceAs (forget _ ⋙ PresheafOfModules.evaluation _ _).PreservesZeroMorphisms
  refine Iff.trans ⟨?_, E.exists_map_kernel_ι_eq (M.overFreeHom s) _⟩
    ((Eq.congr_left (overFreeHom_freeComb s Y a)).trans (sum_smul_map_eq_zero_iff s Y.hom a))
  rintro ⟨z, hz⟩
  rw [← hz]
  exact E.map_map_apply_eq_zero (kernel.condition (M.overFreeHom s)) z

omit [Fintype I] in
/-- Sections of the kernel of `Rᴵ ⟶ M` are determined by their images in `Rᴵ`. -/
private theorem kernel_ι_app_injective (Y : Over U) :
    Function.Injective ((kernel.ι (M.overFreeHom s)).val.app (op Y)) :=
  (ModuleCat.mono_iff_injective _).mp
    (inferInstanceAs (Mono ((evaluation _ (op Y)).map (kernel.ι (M.overFreeHom s)))))

variable {s}

/-- The image in `Rᴵ` of a combination of restrictions of sections of the kernel of `Rᴵ ⟶ M`. -/
private theorem kernel_ι_sum_smul_map {J : Type*} [Fintype J] {Y Z : Over U}
    {k : J → (kernel (M.overFreeHom s)).val.obj (op Y)} {r : J → I → R.obj.obj (op Y.left)}
    (hk : ∀ j, (kernel.ι (M.overFreeHom s)).val.app (op Y) (k j) = freeComb Y (r j))
    (f : Z ⟶ Y) (d : J → R.obj.obj (op Z.left)) :
    (kernel.ι (M.overFreeHom s)).val.app (op Z)
      (∑ j, overScalar Z (d j) • (kernel (M.overFreeHom s)).val.map f.op (k j)) =
      freeComb Z fun i ↦ ∑ j, d j * R.obj.map f.left.op (r j i) := by
  refine Eq.trans ?_ (sum_smul_freeComb Z d fun j i ↦ R.obj.map f.left.op (r j i))
  refine (map_sum ((kernel.ι (M.overFreeHom s)).val.app (op Z)).hom _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine (((kernel.ι (M.overFreeHom s)).val.app (op Z)).hom.map_smul _ _).trans (congrArg _ ?_)
  exact (PresheafOfModules.naturality_apply (kernel.ι (M.overFreeHom s)).val f.op (k j)).trans
    ((congrArg _ (hk j)).trans (map_freeComb f (r j)))

/-- If the germs of the relations `r j` between the `s k` over `Y` span the relations between the
germs of the `s k` at every point of `Y`, then the `r j` generate the kernel of `Rᴵ ⟶ M`
over `Y`. -/
private theorem exists_locallyGenerates_kernel {J : Type*} [Fintype J] (Y : Over U)
    (r : J → I → R.obj.obj (op Y.left))
    (hr : ∀ y (hy : y ∈ Y.left), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun j i ↦ germ R.obj Y.left y hy (r j i)) = germRelations s y (Y.hom.le hy)) :
    ∃ k : J → (kernel (M.overFreeHom s)).val.obj (op Y),
      (kernel (M.overFreeHom s)).LocallyGenerates k := by
  choose k hk using fun j ↦ (exists_kernel_ι_eq_iff s Y (r j)).mpr fun y hy ↦
    hr y hy ▸ Submodule.subset_span ⟨j, rfl⟩
  refine ⟨k, locallyGenerates_iff.mpr fun Z g z ↦
    ((Opens.grothendieckTopology X).mem_over_iff _).mpr fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := (freeComb_bijective Z).2 ((kernel.ι (M.overFreeHom s)).val.app (op Z) z)
  have hcx := (exists_kernel_ι_eq_iff s Z c).mp ⟨z, hc.symm⟩ x hx
  rw [← hr x (g.left.le hx), ← Fintype.range_linearCombination] at hcx
  obtain ⟨d, hd⟩ := hcx
  obtain ⟨W, hWZ, hxW, d, rfl⟩ : ∃ (W : Opens X) (_ : W ≤ Z.left) (hxW : x ∈ W)
      (d' : J → R.obj.obj (op W)), (fun j ↦ germ R.obj W x hxW (d' j)) = d := by
    obtain ⟨W, hWZ, hxW, d', hd'⟩ := exists_le_germ_eq_family R.obj d hx
    exact ⟨W, hWZ, hxW, d', funext hd'⟩
  obtain ⟨V, hxV, a, b, hab⟩ := germ_eq_family R.obj hxW hx
    (fun i ↦ ∑ j, d j * R.obj.map (homOfLE hWZ ≫ g.left).op (r j i)) c fun i ↦ by
      rw [← congrFun hd i]
      exact (germ_sum_mul_map R.obj (homOfLE hWZ ≫ g.left) hxW d fun j ↦ r j i).trans
        (by simp [Fintype.linearCombination_apply])
  refine ⟨V, b, (Sieve.overEquiv_iff _ b).mpr (combinationSieve_apply.mpr
    ⟨fun j ↦ R.obj.map a.op (d j), ?_⟩), hxV⟩
  refine kernel_ι_app_injective s _ ((kernel_ι_sum_smul_map hk _ _).trans ?_)
  let b' : Over.mk (b ≫ Z.hom) ⟶ Z := Over.homMk b
  refine Eq.trans ?_ ((PresheafOfModules.naturality_apply (kernel.ι (M.overFreeHom s)).val b'.op
    z).trans ((congrArg _ hc.symm).trans (map_freeComb b' c))).symm
  refine congrArg _ (funext fun i ↦ ?_)
  refine Eq.trans ?_ (hab i)
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun e ↦ R.obj.map e (r j i)) (Subsingleton.elim _ _)

/-- If finitely many sections over `Y` generate the kernel of `Rᴵ ⟶ M`, then the relations `r j`
between the `s k` which they define have germs spanning the relations between the germs of the
`s k` at every point of `Y`. The morphism `f` is a variable equal to `M.overFreeHom s` because in
the applications it comes from a presentation. -/
private theorem exists_span_eq_germRelations_of_locallyGenerates {J : Type*} [Fintype J]
    {Y : Over U}
    {f : free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) I ⟶ M.over U}
    (hf : M.overFreeHom s = f) {k : J → (kernel f).val.obj (op Y)}
    (h : (kernel f).LocallyGenerates k) :
    ∃ r : J → I → R.obj.obj (op Y.left), ∀ y (hy : y ∈ Y.left),
      Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
        (Set.range fun j i ↦ germ R.obj Y.left y hy (r j i)) =
          germRelations s y (Y.hom.le hy) := by
  subst hf
  choose r hr using fun j ↦
    (freeComb_bijective Y).2 ((kernel.ι (M.overFreeHom s)).val.app (op Y) (k j))
  refine ⟨r, fun y hy ↦ le_antisymm (Submodule.span_le.mpr ?_) fun c hc ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (exists_kernel_ι_eq_iff s Y (r j)).mp ⟨k j, (hr j).symm⟩ y hy
  -- Lift the relation `c` between germs to a relation `c'` between sections over a neighbourhood
  -- `W` of `y`, that is, to a section of the kernel over `W`.
  obtain ⟨W, hWY, hyW, c', rfl, hc'⟩ :=
    exists_germ_eq_and_forall_mem_germRelations s Y.hom hy hc
  obtain ⟨z, hz⟩ := (exists_kernel_ι_eq_iff s (Over.mk (homOfLE hWY ≫ Y.hom)) c').mpr hc'
  let g : Over.mk (homOfLE hWY ≫ Y.hom) ⟶ Y := Over.homMk (homOfLE hWY)
  obtain ⟨V, b, hb, hyV⟩ := ((Opens.grothendieckTopology X).mem_over_iff _).mp
    (locallyGenerates_iff.mp h g z) y hyW
  obtain ⟨d, hd⟩ := combinationSieve_apply.mp ((Sieve.overEquiv_iff _ b).mp hb)
  let b' : Over.mk (b ≫ homOfLE hWY ≫ Y.hom) ⟶ Over.mk (homOfLE hWY ≫ Y.hom) := Over.homMk b
  -- Compare the coefficients of the two expressions of `z` near `y`.
  have hcomb := (kernel_ι_sum_smul_map (fun j ↦ (hr j).symm) (b' ≫ g) d).symm.trans
    ((congrArg _ hd).trans ((PresheafOfModules.naturality_apply
      (kernel.ι (M.overFreeHom s)).val b'.op z).trans
        ((congrArg _ hz).trans (map_freeComb b' c'))))
  have hcoef := (freeComb_bijective _).1 hcomb
  rw [← Fintype.range_linearCombination]
  refine ⟨fun j ↦ germ R.obj V y hyV (d j), funext fun i ↦ ?_⟩
  refine Eq.trans ?_ ((congrArg (germ R.obj V y hyV) (congrFun hcoef i)).trans
    (germ_res_apply R.obj b y hyV (c' i)))
  exact Eq.trans (by simp [Fintype.linearCombination_apply])
    (germ_sum_mul_map R.obj (b ≫ homOfLE hWY) hyV d fun j ↦ r j i).symm

end Kernel

variable (M) in
/-- The relations between finitely many sections of `M` are of finite type if and only if, over
every open `U`, the kernel of every map from a finite free module to `M` is of finite type. This is
the second condition in the definition of a coherent module
([Stacks, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)). -/
theorem hasFiniteTypeRelations_iff_forall_isFiniteType_kernel :
    M.HasFiniteTypeRelations ↔ ∀ (U : Opens X) (I : Type u) [Finite I]
      (f : free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over U) I ⟶ M.over U),
        (kernel f).IsFiniteType := by
  refine ⟨fun hM U I _ f ↦ ?_, fun h ↦ ⟨fun U n s x hx ↦ ?_⟩⟩
  · have := Fintype.ofFinite I
    obtain ⟨s, rfl⟩ : ∃ s, M.overFreeHom s = f :=
      ⟨fun k ↦ M.overSectionsEquiv U ((M.over U).freeHomEquiv f k), by
        simp only [overFreeHom, Equiv.symm_apply_apply]⟩
    choose V hVU hxV n r hr using fun x : U ↦
      isFinitelySpannedNear_iff.mp (isFinitelySpannedNear_germRelations s x.property)
    refine isFiniteType_iff_exists_locallyGenerates.{u, u, u}.mpr ⟨U,
      fun x ↦ Over.mk (homOfLE (hVU x)), (Opens.coversTop_over_iff _).mpr fun x hx ↦
        ⟨⟨x, hx⟩, hxV _⟩, fun x ↦ ⟨n x, ?_⟩⟩
    exact exists_locallyGenerates_kernel _ (r x) (hr x)
  · let s' : ULift.{u} (Fin n) → M.val.obj (op U) := s ∘ Equiv.ulift
    obtain ⟨ι, Y, hY, H⟩ := isFiniteType_iff_exists_locallyGenerates.{u, u, u}.mp
      (h U _ (M.overFreeHom s'))
    obtain ⟨i, hi⟩ := (Opens.coversTop_over_iff Y).mp hY x hx
    obtain ⟨m, k, hk⟩ := H i
    obtain ⟨r, hr⟩ := exists_span_eq_germRelations_of_locallyGenerates rfl hk
    exact .of_comp_equiv Equiv.ulift (.of_span (Y i).hom.le hi r hr)

/-- Finitely many sections of `M` over `U` whose germs span the stalks, together with finitely many
relations whose germs span the relations between their germs, give a finite presentation of `M`
over `U`. -/
private theorem exists_presentation_isFinite {I J : Type u} [Fintype I] [Finite J]
    (s : I → M.val.obj (op U)) (r : J → I → R.obj.obj (op U))
    (hs : ∀ y (hy : y ∈ U), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun i ↦ germ M.val.presheaf U y hy (s i)) = ⊤)
    (hr : ∀ y (hy : y ∈ U), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun j i ↦ germ R.obj U y hy (r j i)) = germRelations s y hy) :
    ∃ p : (M.over U).Presentation, p.IsFinite := by
  have := Fintype.ofFinite J
  obtain ⟨k, hk⟩ := exists_locallyGenerates_kernel (Over.mk (𝟙 U)) r hr
  let G : (M.over U).GeneratingSections := ⟨I, _, (M.locallyGenerates_iff_epi s).mp
    ((locallyGenerates_iff_forall_span_germ_eq_top s).mpr hs)⟩
  exact ⟨⟨G, hk.generatingSections Over.mkIdTerminal⟩,
    ⟨⟨inferInstanceAs (Finite I)⟩, hk.isFiniteType_generatingSections Over.mkIdTerminal⟩⟩

/-- A sheaf of modules is of finite presentation if and only if near every point it has finitely
many sections `s i` whose germs span the stalks, and finitely many families `r j` of coefficients
whose germs span the relations between the germs of the `s i`. -/
theorem isFinitePresentation_iff_exists_span_eq_germRelations :
    M.IsFinitePresentation ↔ ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (I J : Type u) (_ : Fintype I)
      (_ : Finite J) (s : I → M.val.obj (op U)) (r : J → I → R.obj.obj (op U)),
      ∀ y (hy : y ∈ U), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
          (Set.range fun i ↦ germ M.val.presheaf U y hy (s i)) = ⊤ ∧
        Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
          (Set.range fun j i ↦ germ R.obj U y hy (r j i)) = germRelations s y hy := by
  constructor
  · rintro ⟨q, hq⟩ x
    obtain ⟨i, hi⟩ := ((Opens.coversTop_iff X q.X).mp q.coversTop).exists_mem x
    have := hq.isFinite_presentation i
    let G := (q.presentation i).generators
    let K := (q.presentation i).relations
    have := Fintype.ofFinite G.I
    have := Fintype.ofFinite K.I
    have hG : M.overFreeHom (fun k ↦ M.overSectionsEquiv _ (G.s k)) = G.π := by
      simp only [overFreeHom, Equiv.symm_apply_apply]
    obtain ⟨r, hr⟩ := exists_span_eq_germRelations_of_locallyGenerates hG
      (K.locallyGenerates (Over.mk (𝟙 (q.X i))))
    exact ⟨q.X i, hi, G.I, K.I, _, inferInstance, _, r, fun y hy ↦
      ⟨by simpa only [M.overSectionsEquiv_apply] using G.span_germ_eq_top hy, hr y hy⟩⟩
  · intro h
    choose U hU I J _ _ s r h using h
    choose p hp using fun x ↦ exists_presentation_isFinite (s x) (r x) (fun y hy ↦ (h x y hy).1)
      fun y hy ↦ (h x y hy).2
    let q : QuasicoherentData.{u, u, u, u} M :=
      { I := X
        X := U
        coversTop := (Opens.coversTop_iff X U).mpr (.of_forall_exists_mem fun x ↦ ⟨x, hU x⟩)
        presentation := p }
    exact IsFinitePresentation.mk.{u, u, u} ⟨q, .mk (q := q) hp⟩

section Exact

variable {S : ShortComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))}

/-- In an exact sequence `M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of sheaves of modules with `M₁` of finite type and `M₂`
of finite presentation, `M₃` is of finite presentation. -/
theorem IsFinitePresentation.of_exact_of_epi (hS : S.Exact) [Epi S.g] [h₁ : S.X₁.IsFiniteType]
    [h₂ : S.X₂.IsFinitePresentation] : S.X₃.IsFinitePresentation := by
  refine isFinitePresentation_iff_exists_span_eq_germRelations.mpr fun x ↦ ?_
  obtain ⟨U, hxU, I, J, _, _, s, r, h⟩ :=
    isFinitePresentation_iff_exists_span_eq_germRelations.mp h₂ x
  obtain ⟨V, hxV, n, a, ha⟩ := isFiniteType_iff_exists_span_germ_eq_top.mp h₁ x
  -- Near `x`, write the images of the generators of `M₁` as combinations of those of `M₂`.
  obtain ⟨W, hWU, hWV, hxW, c, hc⟩ := PresheafOfModules.exists_forall_germ_eq_linearCombination
    (S := R.obj) x S.X₂.val hxU hxV s (fun k ↦ S.f.val.app (op V) (a k))
      fun k ↦ (h x hxU).1 ▸ Submodule.mem_top
  let t (i : I) : S.X₃.val.obj (op W) :=
    S.X₃.val.map (homOfLE hWU).op (S.g.val.app (op U) (s i))
  let q : J ⊕ ULift.{u} (Fin n) → I → R.obj.obj (op W) :=
    Sum.elim (fun j i ↦ R.obj.map (homOfLE hWU).op (r j i)) (c ∘ ULift.down)
  refine ⟨W, hxW, I, _, inferInstance, inferInstance, t, q, fun y hy ↦ ?_⟩
  have ht : (fun i ↦ germ S.X₃.val.presheaf W y hy (t i)) =
      stalkMapCommRing (S := R.obj) y S.g.val ∘
        fun i ↦ germ S.X₂.val.presheaf U y (hWU hy) (s i) :=
    funext fun i ↦ (germ_res_apply S.X₃.val.presheaf (homOfLE hWU) y hy _).trans
      (stalkMapCommRing_germ (S := R.obj) y S.g.val U (hWU hy) (s i)).symm
  have hq : (fun k i ↦ germ R.obj W y hy (q k i)) =
      Sum.elim (fun j i ↦ germ R.obj U y (hWU hy) (r j i))
        fun k i ↦ germ R.obj W y hy (c k.down i) := by
    funext k i
    obtain j | k := k
    · exact germ_res_apply R.obj (homOfLE hWU) y hy (r j i)
    · rfl
  rw [germRelations_def, ht, hq]
  refine ⟨?_, (exact_stalkMapCommRing_of_exact hS y).span_range_sumElim_eq_ker
    ((h y (hWU hy)).2.trans (germRelations_def _ _))
    (a := fun k : ULift (Fin n) ↦ germ S.X₁.val.presheaf V y (hWV hy) (a k.down)) ?_
    fun k ↦ (hc y hy k.down).symm.trans (stalkMapCommRing_germ (S := R.obj) y S.f.val V _ _).symm⟩
  · refine (congrArg _ (Set.range_comp _ _)).trans ((Submodule.map_span _ _).symm.trans ?_)
    exact (congrArg _ (h y (hWU hy)).1).trans ((Submodule.map_top _).trans
      (LinearMap.range_eq_top.mpr (stalkMapCommRing_surjective_of_epi S.g y)))
  · exact (congrArg (Submodule.span _) (Equiv.ulift.surjective.range_comp
      fun k ↦ germ S.X₁.val.presheaf V y (hWV hy) (a k))).trans (ha y (hWV hy))

/-- Let `M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be exact, let the germs of the `s₁ i` span the stalks of `M₁`, and let
those of the `r j` span the relations between the germs of the `s₃ k`. Then near every point the
`s₃ k` lift to sections `b k` of `M₂`, and the combinations `∑ k, r j k • b k` are the images of
combinations of the `s₁ i` with coefficients `c j i`. -/
private theorem exists_lift_generators_and_relations (hS : S.Exact) [Epi S.g] {U₁ U₃ : Opens X}
    {I₁ I₃ J : Type u} [Fintype I₁] [Fintype I₃] [Finite J] {s₁ : I₁ → S.X₁.val.obj (op U₁)}
    (hs₁ : ∀ y (hy : y ∈ U₁), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun i ↦ germ S.X₁.val.presheaf U₁ y hy (s₁ i)) = ⊤)
    (s₃ : I₃ → S.X₃.val.obj (op U₃)) {r : J → I₃ → R.obj.obj (op U₃)}
    (hr : ∀ y (hy : y ∈ U₃), Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range fun j i ↦ germ R.obj U₃ y hy (r j i)) = germRelations s₃ y hy)
    {x : X} (hx₁ : x ∈ U₁) (hx₃ : x ∈ U₃) :
    ∃ (W : Opens X) (hW₁ : W ≤ U₁) (hW₃ : W ≤ U₃) (_ : x ∈ W) (b : I₃ → S.X₂.val.obj (op W))
      (c : J → I₁ → R.obj.obj (op W)), ∀ y (hy : y ∈ W),
        (stalkMapCommRing (S := R.obj) y S.g.val ∘ fun k ↦ germ S.X₂.val.presheaf W y hy (b k)) =
          (fun k ↦ germ S.X₃.val.presheaf U₃ y (hW₃ hy) (s₃ k)) ∧
        ∀ j, stalkMapCommRing (S := R.obj) y S.f.val (Fintype.linearCombination _
            (fun i ↦ germ S.X₁.val.presheaf U₁ y (hW₁ hy) (s₁ i))
            fun i ↦ germ R.obj W y hy (c j i)) =
          Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj y)
            (fun k ↦ germ S.X₂.val.presheaf W y hy (b k))
            fun k ↦ germ R.obj U₃ y (hW₃ hy) (r j k) := by
  obtain ⟨V, hVU, hxV, b, hb⟩ := PresheafOfModules.exists_forall_stalkMapCommRing_germ_eq
    (S := R.obj) x S.g.val hx₃ s₃ fun j ↦
      LinearMap.range_eq_top.mpr (stalkMapCommRing_surjective_of_epi S.g x) ▸ Submodule.mem_top
  have hr' (y : X) (hy : y ∈ V) : (fun j k ↦ germ R.obj V y hy (R.obj.map (homOfLE hVU).op
      (r j k))) = fun j k ↦ germ R.obj U₃ y (hVU hy) (r j k) :=
    funext₂ fun j k ↦ germ_res_apply R.obj (homOfLE hVU) y hy (r j k)
  obtain ⟨V', hV'V, hxV', a, ha⟩ := exists_forall_stalkMapCommRing_germ_eq_linearCombination
    hS (s := b) (V := V) le_rfl hxV
    (r := fun j k ↦ R.obj.map (homOfLE hVU).op (r j k)) fun y hy ↦ by
      rw [hr' y hy, hr y (hVU hy), germRelations_app, LinearMap.comp_fintypeLinearCombination]
      exact (germRelations_def _ _).trans (congrArg (fun v ↦ LinearMap.ker
        (Fintype.linearCombination _ v)) (funext (hb y hy)).symm)
  obtain ⟨W, hWU, hWV', hxW, c, hc⟩ := PresheafOfModules.exists_forall_germ_eq_linearCombination
    (S := R.obj) x S.X₁.val hx₁ hxV' s₁ a fun j ↦ hs₁ x hx₁ ▸ Submodule.mem_top
  have hWV := hWV'.trans hV'V
  have hbW (y : X) (hy : y ∈ W) : (fun k ↦ germ S.X₂.val.presheaf W y hy
      (S.X₂.val.map (homOfLE hWV).op (b k))) = fun k ↦ germ S.X₂.val.presheaf V y (hWV hy) (b k) :=
    funext fun k ↦ germ_res_apply S.X₂.val.presheaf (homOfLE hWV) y hy (b k)
  refine ⟨W, hWU, hWV.trans hVU, hxW, fun k ↦ S.X₂.val.map (homOfLE hWV).op (b k), c,
    fun y hy ↦ ?_⟩
  rw [hbW y hy]
  exact ⟨funext (hb y (hWV hy)), fun j ↦ (congrArg _ (hc y hy j).symm).trans
    ((ha y (hWV' hy) j).trans (congrArg _ (congrFun (hr' y (hWV hy)) j)))⟩

/-- An extension of sheaves of modules of finite presentation is of finite presentation. -/
theorem IsFinitePresentation.of_exact_of_mono_of_epi (hS : S.Exact) [Mono S.f] [Epi S.g]
    [h₁ : S.X₁.IsFinitePresentation] [h₃ : S.X₃.IsFinitePresentation] :
    S.X₂.IsFinitePresentation := by
  refine isFinitePresentation_iff_exists_span_eq_germRelations.mpr fun x ↦ ?_
  obtain ⟨U₁, hx₁, I₁, J₁, _, _, s₁, r₁, h₁⟩ :=
    isFinitePresentation_iff_exists_span_eq_germRelations.mp h₁ x
  obtain ⟨U₃, hx₃, I₃, J₃, _, _, s₃, r₃, h₃⟩ :=
    isFinitePresentation_iff_exists_span_eq_germRelations.mp h₃ x
  obtain ⟨W, hW₁, hW₃, hxW, b, c, hbc⟩ := exists_lift_generators_and_relations hS
    (fun y hy ↦ (h₁ y hy).1) s₃ (fun y hy ↦ (h₃ y hy).2) hx₁ hx₃
  -- `M₂` is generated by the lifts of the `s₃ k` and the images of the `s₁ i`, and the relations
  -- are the corrected `r₃ j` and the `r₁ l`.
  let t : I₃ ⊕ I₁ → S.X₂.val.obj (op W) :=
    Sum.elim b fun i ↦ S.X₂.val.map (homOfLE hW₁).op (S.f.val.app (op U₁) (s₁ i))
  let q : J₃ ⊕ J₁ → I₃ ⊕ I₁ → R.obj.obj (op W) :=
    Sum.elim (fun j ↦ Sum.elim (fun k ↦ R.obj.map (homOfLE hW₃).op (r₃ j k)) (-c j))
      fun l ↦ Sum.elim 0 fun i ↦ R.obj.map (homOfLE hW₁).op (r₁ l i)
  refine ⟨W, hxW, _, _, inferInstance, inferInstance, t, q, fun y hy ↦ ?_⟩
  have ht : (fun i ↦ germ S.X₂.val.presheaf W y hy (t i)) =
      Sum.elim (fun k ↦ germ S.X₂.val.presheaf W y hy (b k)) (stalkMapCommRing (S := R.obj) y
        S.f.val ∘ fun i ↦ germ S.X₁.val.presheaf U₁ y (hW₁ hy) (s₁ i)) := by
    funext i
    obtain k | i := i
    · rfl
    · exact (germ_res_apply S.X₂.val.presheaf (homOfLE hW₁) y hy _).trans
        (stalkMapCommRing_germ (S := R.obj) y S.f.val U₁ (hW₁ hy) (s₁ i)).symm
  have hq : (fun k i ↦ germ R.obj W y hy (q k i)) = Sum.elim
      (fun j ↦ Sum.elim (fun k ↦ germ R.obj U₃ y (hW₃ hy) (r₃ j k))
        (-fun i ↦ germ R.obj W y hy (c j i)))
      fun l ↦ Sum.elim 0 fun i ↦ germ R.obj U₁ y (hW₁ hy) (r₁ l i) := by
    funext k i
    obtain j | l := k <;> obtain k | i := i
    exacts [germ_res_apply R.obj _ y hy _, map_neg _ _, map_zero _, germ_res_apply R.obj _ y hy _]
  have hex := exact_stalkMapCommRing_of_exact hS y
  rw [germRelations_def, ht, hq]
  refine ⟨hex.span_range_sumElim_eq_top ?_ (h₁ y (hW₁ hy)).1,
    hex.span_range_sumElim_eq_ker_sumElim
      ((mono_iff_forall_injective_stalkMapCommRing S.f).mp inferInstance y)
      ((h₁ y (hW₁ hy)).2.trans (germRelations_def _ _)) ?_ (hbc y hy).2⟩
  · exact (hbc y hy).1 ▸ (h₃ y (hW₃ hy)).1
  · exact (hbc y hy).1 ▸ (h₃ y (hW₃ hy)).2.trans (germRelations_def _ _)

end Exact

section Closure

/-- The cokernel of a map from a sheaf of modules of finite type to one of finite presentation is of
finite presentation. -/
instance isFinitePresentation_cokernel
    {M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (f : M ⟶ N)
    [M.IsFiniteType] [N.IsFinitePresentation] : (cokernel f).IsFinitePresentation :=
  IsFinitePresentation.of_exact_of_epi (ShortComplex.exact_of_g_is_cokernel
    (.mk f (cokernel.π f) (cokernel.condition f)) (cokernelIsCokernel f))

variable (R)

/-- The cokernel of a map of sheaves of modules of finite presentation is of finite presentation. -/
instance _root_.TauCeti.SheafOfModules.isClosedUnderCokernels_isFinitePresentation :
    (isFinitePresentation (TauCeti.SheafOfModules.ringCatSheaf R)).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ (@⟨M, N, f, k, hk, hM, hN⟩)
    have : M.IsFinitePresentation := hM
    have : N.IsFinitePresentation := hN
    have : Epi k.π := epi_of_isColimit_cofork hk
    exact IsFinitePresentation.of_exact_of_epi (ShortComplex.exact_of_g_is_cokernel
      (.mk f k.π k.condition) (hk.ofIsoColimit (isoOfπ k)))

/-- An extension of sheaves of modules of finite presentation is of finite presentation. -/
instance _root_.TauCeti.SheafOfModules.isClosedUnderExtensions_isFinitePresentation :
    (isFinitePresentation (TauCeti.SheafOfModules.ringCatSheaf R)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : S.X₁.IsFinitePresentation := h₁
    have : S.X₃.IsFinitePresentation := h₃
    have := hS.mono_f
    have := hS.epi_g
    exact IsFinitePresentation.of_exact_of_mono_of_epi hS.exact

end Closure

/-- The stalks of a sheaf of modules of finite presentation are finitely presented modules over
the stalks of the sheaf of rings. -/
instance finitePresentation_stalk [M.IsFinitePresentation] (x : X) :
    Module.FinitePresentation ↑(TopCat.Presheaf.stalk R.obj x)
      ↑(TopCat.Presheaf.stalk M.val.presheaf x) := by
  obtain ⟨U, hx, I, J, _, _, s, r, h⟩ :=
    M.isFinitePresentation_iff_exists_span_eq_germRelations.1 ‹_› x
  obtain ⟨hs, hr⟩ := h x hx
  refine Module.finitePresentation_of_surjective
    (Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj x)
      fun i ↦ germ M.val.presheaf U x hx (s i)) ?_ ?_
  · rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  · rw [← germRelations_def, ← hr]
    exact Submodule.fg_span (Set.finite_range _)

end SheafOfModules
