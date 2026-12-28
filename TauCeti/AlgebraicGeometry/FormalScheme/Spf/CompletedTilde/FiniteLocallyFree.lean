/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Sections
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Finite locally free modules `M^Δ` on a formal spectrum

Let `A` be a noetherian adic ring, let `M` be an `A`-module, and let `i^* M~` be the associated
module on `Spf A` (`TauCeti.FormalScheme.Spf.pullbackTilde`), where `i : Spf A ⟶ Spec A` is the
canonical morphism. This file characterizes the modules `M` for which `i^* M~` satisfies a
finiteness condition:

* `i^* M~` is of finite type, or equivalently of finite presentation, if and only if `M` is
  finitely generated;
* `i^* M~` is finite locally free if and only if `M` is finitely generated and projective.

In particular, for a finite `A`-module `M` the coherent module `M^Δ` is locally free of finite rank
exactly when `M` is projective.

A finitely generated `M` is recovered as follows. Near a point of `Spf A` finitely many sections
generate `i^* M~`. Over a small basic open set `D(f)` they are elements of `A_{f} ⊗_A M`, so they
come from a finitely generated submodule `N` of `M`. Since `Spf A` is quasi-compact, one `N`
generates all the stalks `𝒪_{Spf A, 𝔭} ⊗_A M`, and then `N = M`, because the open primes of `A`
include the maximal ideals. If `i^* M~` is moreover locally free, then its stalks are free, so `M`
is flat, and a finitely presented flat module is projective.

## Main results

* `TauCeti.FormalScheme.Spf.isFiniteType_pullbackTilde_obj_iff`,
  `TauCeti.FormalScheme.Spf.isFinitePresentation_pullbackTilde_obj_iff`: the criteria for finite
  type and finite presentation.
* `TauCeti.FormalScheme.Spf.isFiniteLocallyFree_pullbackTilde_obj`: `i^* M~` is finite locally free
  for `M` finitely generated and projective, over any adic ring `A`.
* `TauCeti.FormalScheme.Spf.isFiniteLocallyFree_pullbackTilde_obj_iff`,
  `TauCeti.FormalScheme.Spf.isFiniteLocallyFree_completedTilde_obj_iff`: the criteria for finite
  local freeness.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.10, for
  the functor `M ↦ M^Δ`.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace TensorProduct

namespace TauCeti.FormalScheme.Spf

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

open AdicRing pullbackTilde

variable (M : ModuleCat.{u} A)

/-- Let `N` be a submodule of `M`. The germs of a section of `i^* M~` over `D(f)` which comes from
`A_{f} ⊗_A N` lie in the image of `𝒪_{Spf A, 𝔮} ⊗_A N`. -/
private theorem stalkEquiv_symm_germ_mem_baseChange (f : A) (N : Submodule A M)
    {t : CompletedAway A f ⊗[A] M}
    (ht : t ∈ LinearMap.range (N.subtype.lTensor (CompletedAway A f)))
    {q : carrier A} (hq : q ∈ basicOpen f) :
    (stalkEquiv q M).symm (SheafOfModules.germ ((pullbackTilde A).obj M) hq
      (basicOpenComparison M f t)) ∈ N.baseChange ((ofSpf A).presheaf.stalk q) := by
  obtain ⟨t', rfl⟩ := ht
  refine (congrArg (· ∈ N.baseChange ((ofSpf A).presheaf.stalk q))
    (((stalkEquiv q M).symm_apply_eq).mpr (germ_basicOpenComparison M f hq _))).mpr ?_
  induction t' using TensorProduct.inductionOn with
  | tmul r n =>
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ n.property
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

variable {M} in
/-- A submodule `N` of `M` which generates all the modules `𝒪_{Spf A, 𝔮} ⊗_A M` is equal to `M`. -/
private theorem eq_top_of_forall_baseChange_stalk_eq_top [IsNoetherianRing A] (N : Submodule A M)
    (h : ∀ q : carrier A, N.baseChange ((ofSpf A).presheaf.stalk q) = ⊤) : N = ⊤ :=
  -- the stalks of `ofSpf A`, with their `A`-algebra structures, are by definition those of `Spf A`
  Submodule.Quotient.subsingleton_iff.mp <|
    (subsingleton_iff_forall_subsingleton_stalk_tensorProduct (A := A)).mpr fun q ↦
      (N.baseChange_eq_top_iff_subsingleton _).mp (h q)

/-- If `i^* M~` is of finite type, then `M` is finitely generated. -/
private theorem finite_of_isFiniteType [IsNoetherianRing A]
    [((pullbackTilde A).obj M).IsFiniteType] : Module.Finite A M := by
  -- `Z` is good if some finitely generated submodule of `M` generates the stalks at all `q ∈ Z`
  let P (Z : Set (carrier A)) : Prop := ∃ N : Submodule A M, N.FG ∧
    ∀ q ∈ Z, N.baseChange ((ofSpf A).presheaf.stalk q) = ⊤
  suffices P Set.univ by
    obtain ⟨N, hN, h⟩ := this
    exact ⟨eq_top_of_forall_baseChange_stalk_eq_top N (fun q ↦ h q trivial) ▸ hN⟩
  have : CompactSpace (carrier A) := compactSpace_carrier (IsAdicRing.ideal_spec A).2.1
  refine isCompact_univ.induction_on (p := P) ⟨⊥, Submodule.fg_bot, fun _ h ↦ h.elim⟩
    (fun Z Z' h ⟨N, hN, hZ⟩ ↦ ⟨N, hN, fun q hq ↦ hZ q (h hq)⟩) ?_ fun p _ ↦ ?_
  · rintro Z Z' ⟨N, hN, hZ⟩ ⟨N', hN', hZ'⟩
    refine ⟨N ⊔ N', hN.sup hN', fun q hq ↦ ?_⟩
    rw [Submodule.baseChange_sup]
    exact hq.elim (fun h ↦ by rw [hZ q h, top_sup_eq]) fun h ↦ by rw [hZ' q h, sup_top_eq]
  · obtain ⟨σ, _⟩ :=
      SheafOfModules.IsFiniteType.exists_localGeneratorsData ((pullbackTilde A).obj M)
    obtain ⟨U, -, ⟨i, ⟨g⟩⟩, hpU⟩ := σ.coversTop ⊤ p trivial
    let G := σ.generators i
    have : Finite G.I :=
      (SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType (p := σ) i).finite
    obtain ⟨f, hpf, hfU⟩ := exists_basicOpen_le (g.le hpU)
    -- The generators, as sections over `D(f)`, come from a finitely generated submodule `N`. The
    -- functor `basicOpenSectionsFunctor` only restricts scalars to `A_{f}`, so its values are by
    -- definition the sections over `D(f)`. This is used for `s` and for `germ_res` at the end.
    let s (k : G.I) : (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M) :=
      SheafOfModules.res ((pullbackTilde A).obj M) hfU ((G.s k).val (op (Over.mk (𝟙 (σ.X i)))))
    choose t ht using fun k ↦ (basicOpenComparison_bijective M f).2 (s k)
    obtain ⟨N, _, hN⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite (Set.range t)
      (Set.finite_range t)
    refine ⟨basicOpen f, mem_nhdsWithin_of_mem_nhds ((basicOpen f).isOpen.mem_nhds hpf), N,
      Module.Finite.iff_fg.mp ‹_›, fun q hq ↦ top_le_iff.mp fun x _ ↦ ?_⟩
    -- the stalk at `q ∈ D(f)` is generated by the germs of the generators
    have hx := (G.span_germ_eq_top (hfU hq)).ge (Submodule.mem_top (x := stalkEquiv q M x))
    refine (congrArg (· ∈ N.baseChange _) ((stalkEquiv q M).symm_apply_apply x)).mp
      ((Submodule.span_le (p := (N.baseChange ((ofSpf A).presheaf.stalk q)).comap
        (stalkEquiv q M).symm.toLinearMap)).mpr ?_ hx)
    rintro _ ⟨k, rfl⟩
    have h1 := stalkEquiv_symm_germ_mem_baseChange M f N (hN ⟨k, rfl⟩) hq
    rw [ht] at h1
    exact (congrArg (fun y ↦ (stalkEquiv q M).symm y ∈ N.baseChange _)
      ((SheafOfModules.germ_res _ hfU hq _).trans (SheafOfModules.germ_apply _ _ _))).mp h1

/-- If `M` is a finitely generated projective `A`-module, then the module `i^* M~` on `Spf A` is
finite locally free. The ring `A` need not be noetherian. -/
theorem isFiniteLocallyFree_pullbackTilde_obj [Module.Finite A M] [Module.Projective A M] :
    SheafOfModules.isFiniteLocallyFree (ofSpf A).ringCatSheaf ((pullbackTilde A).obj M) := by
  rw [pullbackTilde_obj]
  -- the equivalence of modules on the scheme `Spec A` with modules on it as a formal scheme is the
  -- identity by definition, so finite local freeness of `M~` on the former is that on the latter
  exact Modules.isFiniteLocallyFree_pullback (ofSpfToSpec A)
    (AlgebraicGeometry.isFiniteLocallyFree_tilde (R := .of A) M)

variable [IsNoetherianRing A]

/-- For a module `M` over a noetherian adic ring `A`, the module `i^* M~` on `Spf A` is of finite
presentation if and only if `M` is finitely generated. -/
@[simp]
theorem isFinitePresentation_pullbackTilde_obj_iff :
    ((pullbackTilde A).obj M).IsFinitePresentation ↔ Module.Finite A M := by
  refine ⟨fun _ ↦ finite_of_isFiniteType M, fun _ ↦ ?_⟩
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  exact isFinitePresentation_pullbackTilde_obj M

/-- For a module `M` over a noetherian adic ring `A`, the module `i^* M~` on `Spf A` is of finite
type if and only if `M` is finitely generated. -/
@[simp]
theorem isFiniteType_pullbackTilde_obj_iff :
    ((pullbackTilde A).obj M).IsFiniteType ↔ Module.Finite A M := by
  refine ⟨fun _ ↦ finite_of_isFiniteType M, fun h ↦ ?_⟩
  have := (isFinitePresentation_pullbackTilde_obj_iff M).mpr h
  infer_instance

/-- For a module `M` over a noetherian adic ring `A`, the module `i^* M~` on `Spf A` is finite
locally free if and only if `M` is finitely generated and projective. -/
theorem isFiniteLocallyFree_pullbackTilde_obj_iff :
    SheafOfModules.isFiniteLocallyFree (ofSpf A).ringCatSheaf ((pullbackTilde A).obj M) ↔
      Module.Finite A M ∧ Module.Projective A M := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ isFiniteLocallyFree_pullbackTilde_obj M⟩
  have hM : Module.Finite A M := (isFinitePresentation_pullbackTilde_obj_iff M).mp h.2
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  have hp (p : carrier A) : Module.Flat ((ofSpf A).presheaf.stalk p)
      ((ofSpf A).presheaf.stalk p ⊗[A] M) := by
    have : Module.Free ((ofSpf A).presheaf.stalk p)
        ((Modules.stalkFunctor (ofSpf A) p).obj ((pullbackTilde A).obj M)) :=
      _root_.SheafOfModules.free_stalk_of_isFiniteLocallyFree (R := (ofSpf A).sheaf) h p
    exact .of_linearEquiv (stalkEquiv p M)
  -- the stalks of `ofSpf A`, with their `A`-algebra structures, are by definition those of `Spf A`
  have : Module.Flat A M := flat_iff_forall_flat_stalk_tensorProduct.mpr hp
  exact ⟨hM, Module.Flat.projective_of_finitePresentation⟩

/-- **The affine criterion for local freeness.** For a finite module `M` over a noetherian adic ring
`A`, the coherent module `M^Δ` on `Spf A` is locally free of finite rank if and only if `M` is
projective. -/
theorem isFiniteLocallyFree_completedTilde_obj_iff (M : FGModuleCat.{u} A) :
    SheafOfModules.isFiniteLocallyFree (ofSpf A).ringCatSheaf ((completedTilde A).obj M).obj ↔
      Module.Projective A M := by
  rw [completedTilde_obj_obj, isFiniteLocallyFree_pullbackTilde_obj_iff]
  exact and_iff_right inferInstance

end TauCeti.FormalScheme.Spf
