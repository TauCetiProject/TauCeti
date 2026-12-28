/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Basic
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# Constant sheaves have trivial monodromy

Let `x` be a geometric point of a scheme `S`. The étale fundamental group at `x` fixes the germs at
`x` of the global sections of a locally constant sheaf of finite `Λ`-modules
(`TauCeti.FiniteEtaleScheme.monodromyRepresentation_germ_of_subsingleton`). Every element of the
stalk of a constant sheaf is the germ of a global section, so the étale fundamental group acts
trivially on the stalks of constant sheaves
(`TauCeti.FiniteEtaleScheme.monodromyRepresentation_constantModuleSheaf`).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory
  TauCeti.AlgebraicGeometry.Scheme

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {x : Spec (.of Ω) ⟶ S}

/-- Monodromy fixes the germs of sections over a finite étale scheme whose geometric fibre has at
most one point, for instance of global sections. -/
theorem monodromyRepresentation_germ_of_subsingleton (F : FiniteLocallyConstantModuleSheaf S Λ)
    (σ : EtaleFundamentalGroup x) {X : FiniteEtaleScheme S} [Subsingleton ((fiber x).obj X)]
    (p : (fiber x).obj X) (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    monodromyRepresentation x F σ (germ x p F.obj s) = germ x p F.obj s := by
  rw [monodromyRepresentation_germ, Subsingleton.elim (σ • p) p]

variable (S) in
/-- The constant étale sheaf on a finite `Λ`-module `M`, as a locally constant sheaf with finite
values. -/
noncomputable def constantModuleSheaf (M : ModuleCat.{u} Λ) [hM : Finite M] :
    FiniteLocallyConstantModuleSheaf S Λ :=
  ⟨(constantSheaf (Scheme.smallEtaleTopology S) (ModuleCat.{u} Λ)).obj M,
    Sheaf.isLocallyConstantIn_constantSheaf hM⟩

variable (S) in
/-- The sheaf underlying `constantModuleSheaf S M` is the constant sheaf on `M`. -/
@[simp]
theorem constantModuleSheaf_obj (M : ModuleCat.{u} Λ) [Finite M] :
    (constantModuleSheaf S M).obj =
      (constantSheaf (Scheme.smallEtaleTopology S) (ModuleCat.{u} Λ)).obj M :=
  (rfl)

/-- **Constant sheaves have trivial monodromy.** -/
@[simp]
theorem monodromyRepresentation_constantModuleSheaf (M : ModuleCat.{u} Λ) [Finite M]
    (σ : EtaleFundamentalGroup x) (a : (etaleStalk Λ x).obj (constantModuleSheaf S M).obj) :
    monodromyRepresentation x (constantModuleSheaf S M) σ a = a := by
  -- The geometric fibre of the terminal finite étale `S`-scheme is a point.
  let T : FiniteEtaleScheme S := ⊤_ _
  have : Unique ((fiber x).obj T) :=
    Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj (fiber x ⋙ FintypeCat.incl) T
      terminalIsTerminal)
  let p : (fiber x).obj T := default
  -- Every element of the stalk of the constant sheaf is the germ there of a constant section.
  obtain ⟨m, rfl⟩ : ∃ m : M, germ x p (constantModuleSheaf S M).obj
      ((toSheafify (Scheme.smallEtaleTopology S) ((Functor.const _).obj M)).app
        (op ((toEtale S).obj T)) m) = a :=
    ⟨((Scheme.pointSmallEtale x).sheafFiberConstantSheafIso M).hom a, by
      rw [germ_def]
      exact (ConcreteCategory.congr_hom ((Scheme.pointSmallEtale x).sheafFiberConstantSheafIso_inv
        M ((toEtale S).obj T) ((fiberCompInclIso x).hom.app T p)).symm _).trans
        (Iso.hom_inv_id_apply _ a)⟩
  exact monodromyRepresentation_germ_of_subsingleton _ σ _ _

end TauCeti.FiniteEtaleScheme
