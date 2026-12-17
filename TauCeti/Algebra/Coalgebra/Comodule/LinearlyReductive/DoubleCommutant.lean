/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# The double commutant theorem for completely reducible comodules

Over any field, the Jacobson density theorem identifies the image of the convolution action on a
finite-dimensional completely reducible comodule, for instance a simple comodule, with the
commutant of its comodule endomorphisms
(`TauCeti.Comodule.range_convolutionAction_eq_centralizer`). If the endomorphisms of a
simple comodule are scalars, the convolution dual therefore acts as every linear endomorphism
(`TauCeti.Comodule.convolutionAction_surjective_of_forall_exists_eq_smul_id`); this is Burnside's
theorem for comodules. Over an algebraically closed field the hypothesis holds by Schur's lemma
(`TauCeti.Comodule.convolutionAction_surjective`).

This uses the full linear dual of the coalgebra, rather than only rational points of
an affine group. It applies to arbitrary coalgebras and includes nonreduced group schemes.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* N. Jacobson, *Basic Algebra II*, 2nd ed., §4.3, the density theorem.
* The double commutant theorem uses `Module.Finite.toModuleEnd_moduleEnd_surjective`.
-/

public section

namespace TauCeti.Comodule

variable {k C M : Type*} [Field k]
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]

attribute [local instance] convolutionModule in
/-- **The double commutant theorem for a completely reducible comodule.** Over any field, the
endomorphisms of a finite-dimensional completely reducible comodule `M` given by the convolution
dual are exactly the linear endomorphisms commuting with every comodule endomorphism of `M`. For
a simple comodule over an algebraically closed field the comodule endomorphisms are the scalars
and this is `TauCeti.Comodule.convolutionAction_surjective`. -/
theorem range_convolutionAction_eq_centralizer [Module.Finite k M]
    (hM : IsCompletelyReducible k C M) :
    Set.range (convolutionAction (R := k) (C := C) (M := M)) =
      Set.centralizer (Set.range fun f : Hom k C M M ↦ f.toLinearMap) := by
  refine Set.Subset.antisymm ?_ fun h hh ↦ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨f, rfl⟩
    exact LinearMap.ext fun m ↦ f.map_convolutionAction a m
  · have : IsSemisimpleModule (WithConv (C →ₗ[k] k)) M :=
      isCompletelyReducible_iff_isSemisimpleModule.mp hM
    have : Module.Finite (Module.End (WithConv (C →ₗ[k] k)) M) M :=
      Module.Finite.of_restrictScalars_finite k _ _
    -- An endomorphism commuting with the comodule endomorphisms is linear over them, so the
    -- Jacobson density theorem realizes it by an element of the convolution dual.
    let h' : Module.End (Module.End (WithConv (C →ₗ[k] k)) M) M :=
      { toFun := h
        map_add' := h.map_add
        map_smul' := fun e m ↦ by
          have he := LinearMap.congr_fun (hh _ ⟨e.toComoduleHom, rfl⟩) m
          rw [mul_apply_eq_comp, mul_apply_eq_comp, Hom.coe_toLinearMap,
            LinearMap.toComoduleHom_apply, LinearMap.toComoduleHom_apply] at he
          exact he.symm }
    obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective h'
    exact ⟨a, LinearMap.ext fun m ↦ LinearMap.congr_fun ha m⟩

/-- **Burnside's theorem for a simple comodule with scalar endomorphisms.** Over any field, if
every comodule endomorphism of a simple comodule is a scalar, then the convolution dual acts as
every linear endomorphism. A simple comodule is automatically finite dimensional. -/
theorem convolutionAction_surjective_of_forall_exists_eq_smul_id
    [IsSimpleOrder (Subcomodule k C M)]
    (h : ∀ f : Hom k C M M, ∃ c : k, f = c • Hom.id k C M) :
    Function.Surjective (convolutionAction (R := k) (C := C) (M := M)) := by
  have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
  rw [← Set.range_eq_univ,
    range_convolutionAction_eq_centralizer isCompletelyReducible_of_isSimpleOrder,
    Set.eq_univ_iff_forall]
  rintro T _ ⟨f, rfl⟩
  obtain ⟨c, rfl⟩ := h f
  simp [← Module.End.one_eq_id]

/-- Over an algebraically closed field, the convolution dual acts as every endomorphism
on a simple comodule, which is automatically finite dimensional. -/
theorem convolutionAction_surjective [IsAlgClosed k] [IsSimpleOrder (Subcomodule k C M)] :
    Function.Surjective (convolutionAction (R := k) (C := C) (M := M)) :=
  convolutionAction_surjective_of_forall_exists_eq_smul_id Hom.exists_eq_smul_id

end TauCeti.Comodule
