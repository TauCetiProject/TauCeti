/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.RingTheory.Grassmannian.Columns
import TauCeti.RingTheory.Grassmannian.Chart.Locus

/-!
# Points of the standard chain incidence scheme given by columns

Let `O` be a commutative ring, `π ∈ O`, `a : Fin r → Fin h`, and let `A` be an `O`-algebra. A point
over `A` of the incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π q a` is a
family of points `F_i` of the Grassmannian of `A^h`, with quotients of rank `q`. If `F_i` is the
kernel of the map `A^h → A^q` with columns `U i k`, `k : Fin h`, then compatibility with the `i`th
transition says that the columns `D_i(k) U i k`, where `D_i` is the diagonal of the transition, are
the images of the columns `U (i + 1) k` under a square matrix. This file constructs the point of the
incidence scheme given by such a family of columns. Over a local ring every point is of this form.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns π U hU hc`: the point given by the
  columns `U`.

## Main results

* `TauCeti.AlgebraicGeometry.map_standardChainTransition_ofColumns_le_iff`: compatibility with a
  transition in terms of columns.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns_left_π`: the `i`th projection of the
  point given by the columns `U` is the point of the Grassmannian with columns `U i`.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns_eq_iff`: two families of columns give
  the same point exactly when they differ by invertible matrices.
* `TauCeti.AlgebraicGeometry.exists_standardChainSchemeHomOfColumns_eq`: over a local ring, every
  point is given by columns.
* `TauCeti.AlgebraicGeometry.SpecMap_comp_standardChainSchemeHomOfColumns_left`: base change applies
  the ring map to the columns.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry TensorProduct Matrix
open Module.Grassmannian (ofColumns toSchemeHom)

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ} {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] (π : O)
  {a : Fin r → Fin h}

/-- The `i`th transition carries the point with columns `V` into the point with columns `U` exactly
when the rescaled columns `U` are the images of the columns `V` under a square matrix. -/
theorem map_standardChainTransition_ofColumns_le_iff (i : Fin r) {U V : Fin h → Fin q → A}
    (hU : Submodule.span A (Set.range U) = ⊤) (hV : Submodule.span A (Set.range V) = ⊤) :
    (ofColumns O V hV).toSubmodule.map ((standardChainTransition O π a i).baseChange A) ≤
        (ofColumns O U hU).toSubmodule ↔
      ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
        algebraMap O A (standardChainDiag π a i k) • U k = C *ᵥ V k := by
  have (k : Fin h) : standardChainTransition O π a i (Pi.single k 1) =
      standardChainDiag π a i k • Pi.single k 1 := by
    ext l
    rcases eq_or_ne l k with rfl | hl <;> simp [*]
  simp_rw [Module.Grassmannian.map_toSubmodule_ofColumns_le_iff, LinearMap.baseChange_tmul, this,
    TensorProduct.tmul_smul, ← algebraMap_smul A (standardChainDiag π a i _), map_smul,
    Module.Grassmannian.columnMap_tmul_single, one_smul]

/-- The point of the incidence scheme given by columns `U` satisfying the equations of the chain:
its `i`th member is the kernel of the map with columns `U i`. -/
noncomputable def standardChainSchemeHomOfColumns (U : Fin r → Fin h → Fin q → A)
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
      algebraMap O A (standardChainDiag π a i k) • U i k = C *ᵥ U (finRotate r i) k) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π q a :=
  transitionSchemeHomEquiv.symm ⟨fun i ↦ ofColumns O (U i) (hU i), fun i ↦
    (map_standardChainTransition_ofColumns_le_iff π i _ _).2 (hc i)⟩

/-- The `i`th projection of the point given by the columns `U` classifies the point of the
Grassmannian with columns `U i`. -/
@[reassoc (attr := simp)]
theorem standardChainSchemeHomOfColumns_left_π (U : Fin r → Fin h → Fin q → A)
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) (hc) (i : Fin r) :
    (standardChainSchemeHomOfColumns π (a := a) U hU hc).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ q) (finRotate r) id
          (standardChainTransition O π a) i =
      toSchemeHom (ofColumns O (U i) (hU i)) :=
  transitionSchemeHomEquiv_symm_apply_π _ i

/-- Two families of columns give the same point of the incidence scheme exactly when, at every
index, they differ by an invertible matrix. -/
theorem standardChainSchemeHomOfColumns_eq_iff {U V : Fin r → Fin h → Fin q → A}
    {hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤} {hc}
    {hV : ∀ i, Submodule.span A (Set.range (V i)) = ⊤} {hc'} :
    standardChainSchemeHomOfColumns π (a := a) U hU hc =
        standardChainSchemeHomOfColumns π V hV hc' ↔
      ∀ i, ∃ g : GL (Fin q) A, ∀ k, g.val *ᵥ U i k = V i k := by
  rw [standardChainSchemeHomOfColumns, standardChainSchemeHomOfColumns, Equiv.apply_eq_iff_eq,
    Subtype.mk.injEq, funext_iff]
  exact forall_congr' fun i ↦ Module.Grassmannian.ofColumns_eq_ofColumns_iff

/-- Over a local ring, every point of the incidence scheme is given by columns. -/
theorem exists_standardChainSchemeHomOfColumns_eq [IsLocalRing A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π q a) :
    ∃ U hU hc, standardChainSchemeHomOfColumns π (a := a) U hU hc = g := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := transitionSchemeHomEquiv.symm.surjective g
  choose U hU hUN using fun i ↦ Module.Grassmannian.exists_ofColumns_eq (N i)
  obtain rfl : (fun i ↦ ofColumns O (U i) (hU i)) = N := funext hUN
  exact ⟨U, hU, fun i ↦ (map_standardChainTransition_ofColumns_le_iff π i _ _).1 (hN i), rfl⟩

/-- Base change of a point given by columns applies the ring map to the entries. -/
theorem SpecMap_comp_standardChainSchemeHomOfColumns_left {B : Type u} [CommRing B] [Algebra O B]
    (f : A →ₐ[O] B) {U : Fin r → Fin h → Fin q → A}
    {hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤} {hc} {V : Fin r → Fin h → Fin q → B}
    {hV : ∀ i, Submodule.span B (Set.range (V i)) = ⊤} {hc'}
    (hf : ∀ i k x, f (U i k x) = V i k x) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (standardChainSchemeHomOfColumns π (a := a) U hU hc).left =
      (standardChainSchemeHomOfColumns π V hV hc').left := by
  obtain rfl : (fun i k ↦ f ∘ U i k) = V := funext₂ fun i k ↦ funext (hf i k)
  refine transitionScheme_hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, Over.w, Over.w]
    simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap]
  · rw [Category.assoc, standardChainSchemeHomOfColumns_left_π,
      standardChainSchemeHomOfColumns_left_π, ← Module.Grassmannian.map_ofColumns f _ (hU i),
      Module.Grassmannian.toSchemeHom_map]

end TauCeti.AlgebraicGeometry
