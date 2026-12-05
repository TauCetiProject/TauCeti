/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import TauCeti.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects

/-!
# Noetherian modules over a preadditive category

A module `M : ModCat C` is Noetherian (Mathlib's `IsNoetherianObject`) when its subobjects satisfy
the ascending chain condition, equivalently its concrete submodules do
(`TauCeti.ModCat.isNoetherianObject_iff_wellFoundedGT_submodule`). As in any abelian category,
Noetherian modules form a Serre class of `ModCat C`
(`TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian`).

A Noetherian module is finitely generated, because `⊤` is a compact element of its subobject
lattice. Suppose every representable module `Hom(-, X)` is Noetherian. Then the finite free
modules are Noetherian, as finite coproducts of representables, and so a module is Noetherian
exactly when it is finitely generated
(`TauCeti.ModCat.isNoetherianObject_iff_isFinitelyGeneratedFunctor`). In this situation every
finitely generated module has a projective resolution by finite free modules
(`TauCeti.ModCat.exists_projectiveResolution_isFiniteFree`): cover the module by a finite free
module, and continue with the kernel, which is again Noetherian and hence finitely generated.
Such resolutions are the input of the comparison between flat and projective dimension.

## References

* H. Cartan and S. Eilenberg, *Homological algebra*, Princeton University Press, 1956,
  Chapter V, Proposition 1.3, p. 78, for resolutions by finitely generated free modules of a
  finitely generated module over a left Noetherian ring.
* M. Auslander, *On the dimension of modules and algebras III. Global dimension*,
  Nagoya Math. J. 9 (1955), 67–77, Theorem 4, p. 70, where such resolutions give the equality of
  left global and weak global dimension of a left Noetherian ring.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A module is Noetherian exactly when its concrete submodules satisfy the ascending chain
condition. -/
theorem isNoetherianObject_iff_wellFoundedGT_submodule (F : ModCat.{w} C) :
    IsNoetherianObject F ↔ WellFoundedGT (Submodule F) := by
  rw [isNoetherianObject_iff_monotone_chain_condition, ← wellFoundedGT_iff_monotone_chain_condition]
  exact ⟨fun _ ↦ (Submodule.orderIsoSubobject F).strictMono.wellFoundedGT,
    fun _ ↦ (Submodule.orderIsoSubobject F).symm.strictMono.wellFoundedGT⟩

/-- A Noetherian module is finitely generated. -/
theorem isFinitelyGeneratedFunctor_of_isNoetherianObject (M : ModCat.{v} C)
    [IsNoetherianObject M] : IsFinitelyGeneratedFunctor M.obj := by
  have := (isNoetherianObject_iff_wellFoundedGT_submodule M).1 inferInstance
  -- The top submodule is compact, hence finitely generated, and it maps onto `M`.
  have hfg := (Submodule.isCompactElement_iff_isFinitelyGeneratedFunctor ⊤).1
    (isSupFiniteCompact_iff_all_elements_compact.1
      (WellFoundedGT.isSupFiniteCompact (α := Submodule M)) ⊤)
  have : Epi (⊤ : Submodule M).ι := (Submodule.range_eq_top_iff _).1 (Submodule.range_ι ⊤)
  have : Epi (⊤ : Submodule M).ι.hom :=
    ((additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.epi_map_iff_epi _).2 this
  exact hfg.of_epi (⊤ : Submodule M).ι.hom

/-! The resolution of a finitely generated module is built by choosing, at each stage, an
epimorphism from a finite free module onto the current finitely generated module, and passing to
its kernel. -/

/-- A chosen finite free module mapping onto a finitely generated module. -/
private def cover (M : {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj}) : ModCat.{v} C :=
  (isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 M.property).choose

private theorem isFiniteFree_cover (M : {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj}) :
    isFiniteFree C (cover M) :=
  (isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 M.property).choose_spec.1

/-- The chosen epimorphism from `cover M` onto `M`. -/
private def coverπ (M : {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj}) :
    cover M ⟶ M.val :=
  (isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 M.property).choose_spec.2.choose

private instance (M : {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj}) :
    Epi (coverπ M) :=
  (isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 M.property).choose_spec.2.choose_spec

section NoetherianRepresentables

variable [∀ X : C, IsNoetherianObject ((yoneda C).obj X)]

/-- If every representable module is Noetherian, then so is every finite free module. -/
theorem isNoetherianObject_of_isFiniteFree {P : ModCat.{v} C} (hP : isFiniteFree C P) :
    IsNoetherianObject P := by
  obtain ⟨n, Y, ⟨e⟩⟩ := isFiniteFree_def.1 hP
  dsimp only [IsNoetherianObject]
  rw [ObjectProperty.is_iff]
  exact isNoetherianObject.prop_of_iso e.symm
    (isNoetherianObject.prop_coproduct fun j ↦ (isNoetherianObject.is_iff _).1 inferInstance)

/-- If every representable module is Noetherian, then a module is Noetherian exactly when it is
finitely generated. -/
theorem isNoetherianObject_iff_isFinitelyGeneratedFunctor (M : ModCat.{v} C) :
    IsNoetherianObject M ↔ IsFinitelyGeneratedFunctor M.obj := by
  refine ⟨fun _ ↦ isFinitelyGeneratedFunctor_of_isNoetherianObject M, fun hM ↦ ?_⟩
  obtain ⟨P, hP, p, _⟩ := isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 hM
  have := isNoetherianObject_of_isFiniteFree hP
  exact isNoetherianObject_of_epi p

/-- The kernel of `coverπ M`, finitely generated as a subobject of a Noetherian module. -/
private def syzygy (M : {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj}) :
    {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj} :=
  ⟨kernel (coverπ M), by
    have := isNoetherianObject_of_isFiniteFree (isFiniteFree_cover M)
    have := isNoetherianObject_of_mono (kernel.ι (coverπ M))
    exact isFinitelyGeneratedFunctor_of_isNoetherianObject _⟩

/-- The iterated syzygies of a finitely generated module. -/
private def syzygies (M : {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj}) :
    ℕ → {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj}
  | 0 => M
  | n + 1 => syzygy (syzygies M n)

private theorem syzygies_succ_val (M : {M : ModCat.{v} C // IsFinitelyGeneratedFunctor M.obj})
    (p : ℕ) : (syzygies M (p + 1)).val = kernel (coverπ (syzygies M p)) := by
  simp only [syzygies, syzygy]

/-- If every representable module is Noetherian, then every finitely generated module has a
projective resolution whose terms are finite free modules. -/
theorem exists_projectiveResolution_isFiniteFree (M : ModCat.{v} C)
    (hM : IsFinitelyGeneratedFunctor M.obj) :
    ∃ P : ProjectiveResolution M, ∀ i, isFiniteFree C (P.complex.X i) := by
  let A := syzygies ⟨M, hM⟩
  -- The inclusion of the `(p + 1)`-st syzygy into the cover of the `p`-th one.
  let ι (p : ℕ) : (A (p + 1)).val ⟶ cover (A p) :=
    eqToHom (syzygies_succ_val _ p) ≫ kernel.ι (coverπ (A p))
  have w (p : ℕ) : ι p ≫ coverπ (A p) = 0 := by simp [ι]
  have hS (p : ℕ) : (ShortComplex.mk _ _ (w p)).ShortExact :=
    ShortComplex.shortExact_of_iso
      (S₁ := ShortComplex.mk _ _ (kernel.condition (coverπ (A p))))
      (ShortComplex.isoMk (eqToIso (syzygies_succ_val _ p)).symm (Iso.refl _) (Iso.refl _)
        (by simp [ι]) (by simp))
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (coverπ (A p))) }
  let K := ChainComplex.of (fun p ↦ cover (A p)) (fun p ↦ coverπ (A (p + 1)) ≫ ι p) fun p ↦ by
    simp only [Category.assoc, reassoc_of% (w (p + 1)), zero_comp, comp_zero]
  have hK (p : ℕ) : isFiniteFree C (K.X p) := by
    rw [ChainComplex.of_X]
    exact isFiniteFree_cover (A p)
  have (p : ℕ) : Projective (K.X p) := projective_of_isFiniteFree (hK p)
  refine ⟨ProjectiveResolution.splice (K := K) (A := fun p ↦ (A p).val) ι (fun p ↦ coverπ (A p)) w
    hS (fun p ↦ by simp [K]), fun i ↦ ?_⟩
  rw [ProjectiveResolution.splice_complex]
  exact hK i

end NoetherianRepresentables

end TauCeti.ModCat
