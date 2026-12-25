/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Relations
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Coherent.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Finsupp.LinearCombination.Ker

/-!
# Coherent sheaves of rings and their modules

Let `R` be a sheaf of commutative rings on a topological space `X`. It is *coherent* when, over
every open `U`, the kernel of every map `Rⁿ ⟶ R` is of finite type
(`CategoryTheory.Sheaf.IsCoherentRing`). A sheaf of `R`-modules is then of finite presentation if and only
if it is of finite type and the kernels of all maps `Rⁿ ⟶ M` over open subsets are of finite type,
that is, if and only if it is a coherent module. The sheaves of modules of finite presentation are
closed under cokernels and extensions over any `R`, and over a coherent `R` also under kernels.

The proofs work with germs, through the submodules `SheafOfModules.germRelations`. The main step is
that over a coherent sheaf of rings the common relations of finitely many finite families of
sections are again of finite type (`SheafOfModules.isFinitelySpannedNear_iInf_ker`), by induction on
the number of families.

## Main results

* `SheafOfModules.isFinitePresentation_iff_of_isCoherentRing`: finite presentation over a coherent
  sheaf of rings.
* `SheafOfModules.isClosedUnderKernels_isFinitePresentation`,
  `SheafOfModules.isClosedUnderCokernels_isFinitePresentation`,
  `SheafOfModules.isClosedUnderExtensions_isFinitePresentation`: closure properties.
* `SheafOfModules.isFinitePresentation_cokernel`: the cokernel of a map from a sheaf of modules of
  finite type to one of finite presentation is of finite presentation.
* `CategoryTheory.Sheaf.IsCoherentRing.of_flat`: `R` is coherent if `X` has a basis of open sets `V`
  for which `R(V)` is a coherent ring and the stalks of `R` at the points of `V` are flat over `R(V)`.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. 61 (1955), §§12–15.
* [Stacks Project, Tag 01BU](https://stacks.math.columbia.edu/tag/01BU).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} {U : Opens X} {x : X}

variable (R) in
/-- A sheaf of commutative rings `R` is **coherent** if the relations between finitely many sections
of `R` over an open set are of finite type. Equivalently, over every open the kernel of every map
from a finite free module to `R` is of finite type
(`SheafOfModules.hasFiniteTypeRelations_iff_forall_isFiniteType_kernel`). -/
abbrev _root_.CategoryTheory.Sheaf.IsCoherentRing : Prop :=
  (unit (TauCeti.SheafOfModules.ringCatSheaf R)).HasFiniteTypeRelations

/-- The relations between the germs of sections of `R`, regarded as sections of the unit module, are
their relations in the ring stalk. -/
theorem germRelations_unit {I : Type*} [Fintype I] (s : I → R.obj.obj (op U)) (hx : x ∈ U) :
    germRelations (M := unit (TauCeti.SheafOfModules.ringCatSheaf R)) s x hx =
      LinearMap.ker (Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj x)
        fun i ↦ germ R.obj U x hx (s i)) := by
  let e : ↑(TopCat.Presheaf.stalk
      (unit (TauCeti.SheafOfModules.ringCatSheaf R)).val.presheaf x) ≃ₗ[
      ↑(TopCat.Presheaf.stalk R.obj x)] ↑(TopCat.Presheaf.stalk R.obj x) :=
    (PresheafOfModules.unitStalkLinearEquivCommRing x R.obj).symm
  refine (germRelations_def _ _).trans ((LinearEquiv.ker_comp e _).symm.trans ?_)
  refine congrArg LinearMap.ker ((LinearMap.comp_fintypeLinearCombination _ _).trans ?_)
  exact congrArg (Fintype.linearCombination _) (funext fun i ↦
    PresheafOfModules.unitStalkLinearEquivCommRing_symm_germ x R.obj U hx (s i))

/-- Over a coherent sheaf of rings, let `w k i` be a finite matrix of sections over `U`. The common
relations between the germs of its columns, that is, the vectors killed by the matrix, are finitely
spanned near every point of `U`. -/
theorem isFinitelySpannedNear_iInf_ker [R.IsCoherentRing] {I K : Type*} [Finite I] [Fintype K]
    (w : K → I → R.obj.obj (op U)) (hx : x ∈ U) :
    IsFinitelySpannedNear (R := R) (U := U) (fun y hy ↦
      ⨅ i, LinearMap.ker (Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj y)
        fun k ↦ germ R.obj U y hy (w k i))) x := by
  classical
  have := Fintype.ofFinite I
  suffices H : ∀ t : Finset I, IsFinitelySpannedNear (R := R) (U := U) (fun y hy ↦
      ⨅ i ∈ t, LinearMap.ker (Fintype.linearCombination ↑(TopCat.Presheaf.stalk R.obj y)
        fun k ↦ germ R.obj U y hy (w k i))) x by
    simpa using H Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine .of_span le_rfl hx (fun k ↦ Pi.single k 1) fun y hy ↦ ?_
    -- the empty intersection is everything, which the standard basis vectors span
    refine .trans ?_ (by simp : ⊤ = _)
    refine Eq.trans (congrArg (Submodule.span _) (congrArg Set.range (funext fun k ↦ ?_)))
      ((Pi.basisFun ↑(TopCat.Presheaf.stalk R.obj y) K).span_eq)
    funext k'
    by_cases h : k' = k <;> simp [h]
  | insert a t _ ih =>
    obtain ⟨V, hVU, hxV, n, r, hr⟩ := isFinitelySpannedNear_iff.mp ih
    -- a combination of the `r j` is a relation between the `w k a` exactly when its coefficients
    -- are a relation between the values of the `r j` on the column `a`
    have h := isFinitelySpannedNear_germRelations
      (M := unit (TauCeti.SheafOfModules.ringCatSheaf R))
      (fun j ↦ ∑ k, r j k * R.obj.map (homOfLE hVU).op (w k a)) hxV
    refine h.of_eq_map hVU r _ (fun _ _ _ _ ↦ rfl) fun y hy ↦ ?_
    rw [Finset.iInf_insert, ← hr y hy, inf_comm]
    refine Eq.trans ?_ (congrArg (Submodule.map _) (germRelations_unit _ hy).symm)
    refine Fintype.span_range_inf_ker_eq_map _
      (LinearMap.id (M := ↑(TopCat.Presheaf.stalk R.obj y))) Function.injective_id _ _ fun j ↦ ?_
    exact (germ_sum_mul_map y (homOfLE hVU) hy (r j) fun k ↦ w k a).trans
      (by simp [Fintype.linearCombination_apply])

/-- Over a coherent sheaf of rings, the relations between finitely many sections of a sheaf of
modules of finite presentation are of finite type. -/
instance (priority := 100) hasFiniteTypeRelations_of_isFinitePresentation [R.IsCoherentRing]
    [hM : M.IsFinitePresentation] : M.HasFiniteTypeRelations where
  isFinitelySpannedNear_fin U n t x hx := by
    classical
    obtain ⟨V, hxV, I, J, _, _, s, r, h⟩ :=
      isFinitePresentation_iff_exists_span_eq_germRelations.mp hM x
    have := Fintype.ofFinite J
    obtain ⟨W, hWV, hWU, hxW, a, ha⟩ := PresheafOfModules.exists_forall_germ_eq_linearCombination
      (S := R.obj) x M.val hxV hx s t fun k ↦ (h x hxV).1 ▸ Submodule.mem_top
    -- near `x` write the `t k` as combinations of the generators `s i` with coefficients `a k i`;
    -- a relation between the `t k` is then a combination of the rows of `a` which is one of `r`
    refine (isFinitelySpannedNear_iInf_ker
      (Sum.elim a fun j i ↦ R.obj.map (homOfLE hWV).op (r j i)) hxW).of_eq_map_fst hWU
        fun y hy ↦ ?_
    rw [germRelations_def, funext (ha y hy)]
    refine (Fintype.ker_linearCombination_linearCombination
      ((h y (hWV hy)).2.trans (germRelations_def _ _)) _).trans ?_
    congr 1
    refine iInf_congr fun i ↦ congrArg (fun v ↦ LinearMap.ker (Fintype.linearCombination _ v))
      (funext ?_)
    rintro (k | j)
    · rfl
    · exact (germ_res_apply R.obj _ y hy (r j i)).symm

/-- A sheaf of modules of finite type whose relations between finitely many sections are of finite
type is of finite presentation. This holds over any sheaf of commutative rings. -/
theorem IsFinitePresentation.of_hasFiniteTypeRelations [hM : M.IsFiniteType]
    [M.HasFiniteTypeRelations] : M.IsFinitePresentation := by
  refine isFinitePresentation_iff_exists_span_eq_germRelations.mpr fun x ↦ ?_
  obtain ⟨U, hx, n, s, hs⟩ := isFiniteType_iff_exists_span_germ_eq_top.mp hM x
  obtain ⟨V, hVU, hxV, m, r, hr⟩ := isFinitelySpannedNear_iff.mp
    (isFinitelySpannedNear_germRelations (s ∘ Equiv.ulift.{u}) hx)
  refine ⟨V, hxV, ULift (Fin n), ULift (Fin m), inferInstance, inferInstance,
    fun i ↦ M.val.map (homOfLE hVU).op (s i.down), r ∘ Equiv.ulift, fun y hy ↦ ⟨?_, ?_⟩⟩
  · refine Eq.trans (congrArg (Submodule.span _) ?_) (hs y (hVU hy))
    refine Eq.trans ?_ (Equiv.ulift.{u}.surjective.range_comp _)
    exact congrArg Set.range (funext fun i ↦ germ_res_apply M.val.presheaf _ y hy _)
  · refine Eq.trans ?_ ((hr y hy).trans
      (germRelations_map (homOfLE hVU) (s ∘ Equiv.ulift.{u}) hy).symm)
    exact congrArg (Submodule.span _) (Equiv.ulift.{u}.surjective.range_comp
      fun j i ↦ germ R.obj V y hy (r j i))

/-- **Over a coherent sheaf of rings, finite presentation is coherence**: a sheaf of modules is of
finite presentation if and only if it is of finite type and the relations between finitely many of
its sections are of finite type. -/
theorem isFinitePresentation_iff_of_isCoherentRing [R.IsCoherentRing] :
    M.IsFinitePresentation ↔ M.IsFiniteType ∧ M.HasFiniteTypeRelations :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ .of_hasFiniteTypeRelations⟩

section Closure

variable (R)

/-- Over a coherent sheaf of rings, the kernel of a map of sheaves of modules of finite presentation
is of finite presentation. -/
instance isClosedUnderKernels_isFinitePresentation [R.IsCoherentRing] :
    (isFinitePresentation (TauCeti.SheafOfModules.ringCatSheaf R)).IsClosedUnderKernels where
  kernels_le := by
    rintro _ (@⟨M, N, f, k, hk, hM, hN⟩)
    have : M.IsFinitePresentation := hM
    have : N.IsFinitePresentation := hN
    have : Mono k.ι := mono_of_isLimit_fork hk
    have hS := ShortComplex.exact_of_f_is_kernel (.mk k.ι f k.condition)
      (hk.ofIsoLimit (isoOfι k))
    have : IsFiniteType.{u, u, u} k.pt := .of_exact_of_mono hS
    have : HasFiniteTypeRelations k.pt := .of_mono k.ι
    exact IsFinitePresentation.of_hasFiniteTypeRelations

variable {R} in
/-- The cokernel of a map from a sheaf of modules of finite type to one of finite presentation is of
finite presentation. -/
instance isFinitePresentation_cokernel
    {M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (f : M ⟶ N)
    [M.IsFiniteType] [N.IsFinitePresentation] : (cokernel f).IsFinitePresentation :=
  IsFinitePresentation.of_exact_of_epi (ShortComplex.exact_of_g_is_cokernel
    (.mk f (cokernel.π f) (cokernel.condition f)) (cokernelIsCokernel f))

/-- The cokernel of a map of sheaves of modules of finite presentation is of finite presentation. -/
instance isClosedUnderCokernels_isFinitePresentation :
    (isFinitePresentation (TauCeti.SheafOfModules.ringCatSheaf R)).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ (@⟨M, N, f, k, hk, hM, hN⟩)
    have : M.IsFinitePresentation := hM
    have : N.IsFinitePresentation := hN
    have : Epi k.π := epi_of_isColimit_cofork hk
    exact IsFinitePresentation.of_exact_of_epi (ShortComplex.exact_of_g_is_cokernel
      (.mk f k.π k.condition) (hk.ofIsoColimit (isoOfπ k)))

/-- An extension of sheaves of modules of finite presentation is of finite presentation. -/
instance isClosedUnderExtensions_isFinitePresentation :
    (isFinitePresentation (TauCeti.SheafOfModules.ringCatSheaf R)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : S.X₁.IsFinitePresentation := h₁
    have : S.X₃.IsFinitePresentation := h₃
    have := hS.mono_f
    have := hS.epi_g
    exact IsFinitePresentation.of_exact_of_mono_of_epi hS.exact

end Closure

/-- **A criterion for coherence.** A sheaf of commutative rings `R` is coherent if every point of an
open `U` has an open neighbourhood `V ⊆ U` such that `R(V)` is a coherent ring, for instance a
noetherian one, and the maps from `R(V)` to the stalks of `R` at the points of `V` are flat. -/
theorem _root_.CategoryTheory.Sheaf.IsCoherentRing.of_flat (h : ∀ (U : Opens X) (x : X), x ∈ U →
    ∃ V ≤ U, x ∈ V ∧ TauCeti.IsCoherentRing (R.obj.obj (op V)) ∧
      ∀ y (hy : y ∈ V), (germ R.obj V y hy).hom.Flat) : R.IsCoherentRing where
  isFinitelySpannedNear_fin U n s x hx := by
    obtain ⟨V, hVU, hxV, hV, hflat⟩ := h U x hx
    let a (i : Fin n) : R.obj.obj (op V) := R.obj.map (homOfLE hVU).op (s i)
    obtain ⟨m, r, hr⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      ((Module.isCoherent_iff_forall_fg_ker.mp hV).2 n (Fintype.linearCombination _ a))
    refine .of_span hVU hxV r fun y hy ↦ ?_
    algebraize [(germ R.obj V y hy).hom]
    have : Module.Flat (R.obj.obj (op V)) ↑(TopCat.Presheaf.stalk R.obj y) := hflat y hy
    refine (Fintype.span_algebraMap_eq_ker_linearCombination
      (B := ↑(TopCat.Presheaf.stalk R.obj y)) hr).trans ?_
    refine Eq.trans ?_ (germRelations_unit s (hVU hy)).symm
    exact congrArg (fun v ↦ LinearMap.ker (Fintype.linearCombination _ v))
      (funext fun i ↦ germ_res_apply R.obj _ y hy (s i))

end SheafOfModules
