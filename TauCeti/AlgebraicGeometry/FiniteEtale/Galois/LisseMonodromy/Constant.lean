/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Basic
import TauCeti.CategoryTheory.Sites.ConstantSheaf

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
  let J := Scheme.smallEtaleTopology S
  let c := toSheafify J ((Functor.const _).obj M)
  -- The germ of a section `s` is the germ of a section `c m` of the constant presheaf.
  obtain ⟨U, u, s, rfl⟩ := (Scheme.pointSmallEtale x).toPresheafFiber_jointly_surjective
    (P := (constantModuleSheaf S M).obj.obj) a
  obtain ⟨V, f, ⟨m, hm⟩, v, rfl⟩ := (Scheme.pointSmallEtale x).jointly_surjective _
    (Presheaf.imageSieve_mem J c s) u
  -- This section extends to the terminal finite étale `S`-scheme, whose fibre is a point.
  let T : FiniteEtaleScheme S := ⊤_ _
  let g : V ⟶ (toEtale S).obj T :=
    (IsTerminal.isTerminalObj (toEtale S) T terminalIsTerminal).from V
  have : Subsingleton ((fiber x).obj T) :=
    (Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj (fiber x ⋙ FintypeCat.incl) T
      terminalIsTerminal)).instSubsingleton
  obtain ⟨p, hp⟩ := ((fiberCompInclIso x).app T).toEquiv.surjective
    ((Scheme.pointSmallEtale x).fiber.map g v)
  have key : (Scheme.pointSmallEtale x).toPresheafFiber U ((Scheme.pointSmallEtale x).fiber.map f v)
      (constantModuleSheaf S M).obj.obj s =
        germ x p (constantModuleSheaf S M).obj (c.app (op ((toEtale S).obj T)) m) := by
    refine (GrothendieckTopology.Point.toPresheafFiber_w_apply _ f v _ s).symm.trans ?_
    refine (congrArg _ (hm.symm.trans (toSheafify_app_const_map_apply J M g.op m).symm)).trans ?_
    refine (GrothendieckTopology.Point.toPresheafFiber_w_apply _ g v _ _).trans ?_
    exact congrArg (fun q : (Scheme.pointSmallEtale x).fiber.obj ((toEtale S).obj T) ↦
      (Scheme.pointSmallEtale x).toPresheafFiber _ q (constantModuleSheaf S M).obj.obj
        (c.app (op ((toEtale S).obj T)) m)) hp.symm
  exact (congrArg _ key).trans
    ((monodromyRepresentation_germ_of_subsingleton _ σ p _).trans key.symm)

end TauCeti.FiniteEtaleScheme
