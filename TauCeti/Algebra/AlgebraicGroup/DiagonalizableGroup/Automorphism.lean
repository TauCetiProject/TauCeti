/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.Group.Action.End
import Mathlib.Tactic.DSimpPercent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# Automorphisms of a diagonalizable group from automorphisms of its character group

Let `Γ` act by automorphisms on a commutative group `G`. Then `Γ` acts on the coordinate ring
`R[G]` of the diagonalizable group `D(G)`. For example, a finite quotient of a Galois group acts on
the dual group of a torus through its action on the cocharacters of the torus.

The action on `G` can be given by a homomorphism `β : Γ →* MulAut G` instead of an instance. On the
`A`-points `G →* Aˣ` of `D(G)` the element `γ` then acts by `χ ↦ χ ∘ (β γ)⁻¹`.

## Main definitions

* `TauCeti.DiagonalizableGroup.monoidAlgebraAut`: the action of `Γ` on `R[G]`, as a homomorphism to
  the automorphisms of the commutative Hopf algebra `R[G]`.
* `MonoidHom.diagonalizableAction`: the action of `Γ` on `R[G]` given by `β : Γ →* MulAut G`.

## Main results

* `MonoidHom.ker_diagonalizableAction`: over a nontrivial ring, `Γ` acts on `R[G]` with the same
  kernel as on `G`.
* `MonoidHom.pointsMulEquiv_pointsAction_diagonalizableAction`: the action on points is the dual
  action on homomorphisms.
* `MonoidHom.diagonalizableAction_hom_comp_mapDomain_iff`: over a nontrivial ring, a homomorphism of
  character groups is equivariant exactly when the induced homomorphism of Hopf algebras is.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.5 (diagonalizable groups).
-/

public section

open CategoryTheory

universe u w

namespace TauCeti.DiagonalizableGroup

variable (R : Type u) [CommRing R] (Γ : Type*) [Group Γ] (G : Type w) [CommGroup G]
  [MulDistribMulAction Γ G]

/-- An action of `Γ` on the character group `G` by automorphisms gives an action on `R[G]`, the
coordinate ring of the diagonalizable group `D(G)`. -/
noncomputable def monoidAlgebraAut : Γ →* Aut (_root_.CommHopfAlgCat.of R (MonoidAlgebra R G)) where
  toFun γ := .of (_root_.CommHopfAlgCat.isoMk
    (MonoidAlgebra.domCongrBialgEquiv R R (MulDistribMulAction.toMulEquiv G γ)))
  map_one' := by
    ext g
    simp
  map_mul' γ δ := by
    ext g
    simp [mul_smul]

/-- The automorphism given by `γ` sends the character `g` to `γ • g`. -/
@[simp]
theorem monoidAlgebraAut_single (γ : Γ) (g : G) (r : R) :
    (dsimp% only ((monoidAlgebraAut R Γ G γ).asIso.hom.hom (MonoidAlgebra.single g r))) =
      MonoidAlgebra.single (γ • g) r :=
  MonoidAlgebra.domCongrBialgEquiv_single _ g r

end TauCeti.DiagonalizableGroup

namespace MonoidHom

open TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {G G' : Type w} [CommGroup G] [CommGroup G']
  (β : Γ →* MulAut G) (R : Type u) [CommRing R]

/-- A homomorphism `β : Γ →* MulAut G` gives an action of `Γ` on `R[G]`, the coordinate ring of the
diagonalizable group `D(G)`. -/
noncomputable def diagonalizableAction :
    Γ →* Aut (_root_.CommHopfAlgCat.of R (MonoidAlgebra R G)) :=
  (monoidAlgebraAut R (MulAut G) G).comp β

/-- The automorphism given by `γ` sends the character `g` to `β γ g`. -/
@[simp]
theorem diagonalizableAction_single (γ : Γ) (g : G) (r : R) :
    (dsimp% only ((β.diagonalizableAction R γ).asIso.hom.hom (MonoidAlgebra.single g r))) =
      MonoidAlgebra.single (β γ g) r := by
  rw [diagonalizableAction, comp_apply]
  exact (monoidAlgebraAut_single R (MulAut G) G (β γ) g r).trans (by rw [MulAut.smul_def])

/-- The automorphism given by `γ` is induced by the automorphism `β γ` of `G`. -/
theorem diagonalizableAction_asIso_hom (γ : Γ) :
    (β.diagonalizableAction R γ).asIso.hom =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R (β γ).toMonoidHom) := by
  ext g
  simp

/-- The trivial action on characters gives the trivial action on `R[G]`. -/
@[simp]
theorem diagonalizableAction_one : (1 : Γ →* MulAut G).diagonalizableAction R = 1 := by
  rw [diagonalizableAction, comp_one]

/-- Restricting the action on characters along `f` restricts the action on `R[G]` along `f`. -/
theorem diagonalizableAction_comp (f : Γ' →* Γ) :
    (β.comp f).diagonalizableAction R = (β.diagonalizableAction R).comp f := by
  rw [diagonalizableAction, diagonalizableAction, comp_assoc]

/-- An element that acts trivially on `G` acts trivially on `R[G]`. -/
theorem ker_le_ker_diagonalizableAction : β.ker ≤ (β.diagonalizableAction R).ker := fun γ hγ ↦ by
  rw [mem_ker] at hγ ⊢
  rw [diagonalizableAction, comp_apply, hγ, map_one]

/-- Over a nontrivial ring, an element acts trivially on `R[G]` exactly when it acts trivially on
`G`. -/
@[simp]
theorem ker_diagonalizableAction [Nontrivial R] : (β.diagonalizableAction R).ker = β.ker := by
  refine le_antisymm (fun γ h ↦ MulEquiv.ext fun g ↦ ?_) (β.ker_le_ker_diagonalizableAction R)
  have hg := β.diagonalizableAction_single R γ g 1
  rw [mem_ker.1 h] at hg
  exact (MonoidAlgebra.single_left_injective one_ne_zero (by simpa using hg)).symm

/-- **The action on the points of a diagonalizable group.** Under `D(G)(A) = (G →* Aˣ)`, the
element `γ` acts by `χ ↦ χ ∘ (β γ)⁻¹`. -/
theorem pointsMulEquiv_pointsAction_diagonalizableAction {A : Type*} [CommRing A] [Algebra R A]
    (γ : Γ) (x : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointsMulEquiv (pointsAction (β.diagonalizableAction R) A γ x) =
      β.dualAction Aˣ γ (pointsMulEquiv x) := by
  ext g
  rw [pointsMulEquiv_apply, charOfPoint_apply_coe, pointsAction_apply_apply, ← map_inv,
    diagonalizableAction_single, dualAction_apply, pointsMulEquiv_apply, charOfPoint_apply_coe,
    map_inv, MulAut.inv_def]

variable {β} in
/-- **Naturality in the character group.** If `f : G' →* G` intertwines `β' γ'` with `β γ`, then
`R[f] : R[G'] → R[G]`, the homomorphism `D(G) → D(G')` on coordinate rings, intertwines the actions
of `γ'` and `γ`. -/
theorem diagonalizableAction_hom_comp_mapDomain {β' : Γ' →* MulAut G'} {f : G' →* G} {γ : Γ}
    {γ' : Γ'} (h : ∀ g, f (β' γ' g) = β γ (f g)) :
    (β'.diagonalizableAction R γ').asIso.hom ≫
        _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f) =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f) ≫
        (β.diagonalizableAction R γ).asIso.hom := by
  ext g
  simp [h]

variable {β} {R} in
/-- Over a nontrivial ring, `R[f] : R[G'] → R[G]` intertwines the actions of `γ'` and `γ` exactly
when `f : G' →* G` intertwines `β' γ'` with `β γ`. -/
theorem diagonalizableAction_hom_comp_mapDomain_iff [Nontrivial R] {β' : Γ' →* MulAut G'}
    {f : G' →* G} {γ : Γ} {γ' : Γ'} :
    (β'.diagonalizableAction R γ').asIso.hom ≫
          _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f) =
        _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f) ≫
          (β.diagonalizableAction R γ).asIso.hom ↔
      ∀ g, f (β' γ' g) = β γ (f g) := by
  refine ⟨fun h g ↦ ?_, diagonalizableAction_hom_comp_mapDomain R⟩
  have hg := DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom h)
    (MonoidAlgebra.single g 1)
  exact MonoidAlgebra.single_left_injective (one_ne_zero (α := R)) (by simpa using hg)

end MonoidHom
