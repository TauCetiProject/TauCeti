/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Condensed.Epi
public import Mathlib.Condensed.Functors
public import Mathlib.Condensed.TopComparison

/-!
# Morphisms out of the condensed set of a compact Hausdorff space

The condensed set `S.toCondensed` of a compact Hausdorff space `S` is by definition the lifted
representable sheaf of `S` on the coherent site, so Mathlib's sheaf Yoneda equivalence
`CategoryTheory.GrothendieckTopology.uliftYonedaEquiv` identifies morphisms out of it with sections
over `S`. Consequently a morphism `f : S.toCondensed ⟶ Y` factors through `p : X ⟶ Y` if and only
if the section of `Y` given by `f` lifts to a section of `X` along `p`
(`CompHaus.exists_comp_eq_iff_exists_app_eq`). In particular a morphism of condensed sets through
which every morphism out of the condensed set of a compact Hausdorff space factors is an
epimorphism (`CondensedSet.epi_of_forall_exists_comp_eq`).

The condensed set of a compact Hausdorff space `T` is also the condensed set of the topological
space `ULift T`, in the universe of Mathlib's `TopCat.toCondensedSet`
(`CompHaus.toCondensedIsoToCondensedSet`): on sections over `S`, both are the continuous maps
`S → T`.

The identification of `S.toCondensed` with the lifted representable sheaf holds by definition but
not reducibly, so `rw` and `simp` cannot apply Mathlib's Yoneda lemmas to composites out of
`S.toCondensed`; the lemma here records the factorisation criterion once, so that its users need
not unfold the identification themselves.
-/

public section

universe u

open CategoryTheory Opposite

namespace CompHaus

/-- A morphism from the condensed set of a compact Hausdorff space `S` factors through `p` if and
only if the corresponding section over `S` lifts along `p`. -/
theorem exists_comp_eq_iff_exists_app_eq {S : CompHaus.{u}} {X Y : CondensedSet.{u}}
    (f : S.toCondensed ⟶ Y) (p : X ⟶ Y) :
    (∃ f' : S.toCondensed ⟶ X, f' ≫ p = f) ↔
      ∃ x, p.hom.app (op S) x = (coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1} f := by
  let K := coherentTopology CompHaus.{u}
  constructor
  · -- The section of a composite is the image of the section (Mathlib's `uliftYonedaEquiv_comp`).
    rintro ⟨f', rfl⟩
    exact ⟨K.uliftYonedaEquiv.{u + 1} f', rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨K.uliftYonedaEquiv.{u + 1}.symm x, (K.uliftYonedaEquiv_symm_naturality_right S p x).trans
      ((congrArg K.uliftYonedaEquiv.{u + 1}.symm hx).trans (Equiv.symm_apply_apply _ f))⟩

/-- The condensed set of a compact Hausdorff space `T` is the condensed set of the topological
space `ULift T`: a continuous map `S → T` is the same as a continuous map `S → ULift T`. -/
noncomputable def toCondensedIsoToCondensedSet (T : CompHaus.{u}) :
    T.toCondensed ≅ (TopCat.of (ULift.{u + 1} T)).toCondensedSet :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents (fun S ↦ Equiv.toIso
    { toFun (g : ULift.{u + 1} (S.unop ⟶ T)) := ⟨ULift.up ∘ g.down.hom.hom, by fun_prop⟩
      invFun (f : C(S.unop, ULift.{u + 1} T)) :=
        ⟨CompHausLike.ofHom _ ⟨ULift.down ∘ f, by fun_prop⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- On sections over `S`, `CompHaus.toCondensedIsoToCondensedSet` regards a continuous map `S → T`
as a continuous map `S → ULift T`. -/
@[simp]
lemma toCondensedIsoToCondensedSet_hom_hom_app_apply (T : CompHaus.{u}) (S : CompHaus.{u}ᵒᵖ)
    (g : ULift.{u + 1} (S.unop ⟶ T)) (x : S.unop) :
    DFunLike.coe (F := C(S.unop, ULift.{u + 1} T))
      (T.toCondensedIsoToCondensedSet.hom.hom.app S g) x = ULift.up (g.down x) :=
  (rfl)

/-- On sections over `S`, the inverse of `CompHaus.toCondensedIsoToCondensedSet` regards a
continuous map `S → ULift T` as a continuous map `S → T`. -/
@[simp]
lemma toCondensedIsoToCondensedSet_inv_hom_app_apply (T : CompHaus.{u}) (S : CompHaus.{u}ᵒᵖ)
    (f : C(S.unop, ULift.{u + 1} T)) (x : S.unop) :
    (dsimp% ULift.down (α := S.unop ⟶ T) (T.toCondensedIsoToCondensedSet.inv.hom.app S f)) x =
      (f x).down :=
  (rfl)

end CompHaus

namespace CondensedSet

/-- A morphism `ψ` of condensed sets through which every morphism from the condensed set of a
compact Hausdorff space factors is an epimorphism. -/
theorem epi_of_forall_exists_comp_eq {Y W : CondensedSet.{u}} (ψ : Y ⟶ W)
    (h : ∀ (K : CompHaus.{u}) (z : K.toCondensed ⟶ W), ∃ z' : K.toCondensed ⟶ Y, z' ≫ ψ = z) :
    Epi ψ := by
  rw [epi_iff_locallySurjective_on_compHaus]
  intro K y
  obtain ⟨x, hx⟩ := (CompHaus.exists_comp_eq_iff_exists_app_eq _ ψ).1
    (h K ((coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1}.symm y))
  exact ⟨K, 𝟙 K, Function.surjective_id, x, by
    rw [hx, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (W.obj.map_id (op K)) y).symm⟩

end CondensedSet
