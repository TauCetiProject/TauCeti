/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.RepresentationTheory.Irreducible

/-!
# Simple comodules and the convolution action

Over a field, stability under every contraction of a coaction is equivalent to being
a subcomodule. Consequently a simple comodule is irreducible as a representation of
the multiplicative monoid of the convolution dual. Over an algebraically closed field,
Burnside's theorem then makes the convolution action surjective onto all endomorphisms
of a finite-dimensional simple comodule. Over an arbitrary field, the Jacobson density theorem
identifies the image of the convolution action on a finite-dimensional completely reducible
comodule, for instance a simple comodule, with the commutant of its comodule endomorphisms
(`TauCeti.Comodule.range_convolutionAction_eq_centralizer`).

This uses the full linear dual of the coalgebra, rather than only rational points of
an affine group. It applies to arbitrary coalgebras and includes nonreduced group schemes.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* The density step uses `Representation.asAlgebraHom_surjective_of_isIrreducible`.
* The double commutant theorem uses `Module.Finite.toModuleEnd_moduleEnd_surjective`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {k C M : Type*} [Field k]
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]

/-- A simple comodule is irreducible under the multiplicative monoid of its convolution dual. -/
theorem isIrreducible_convolutionAction [IsSimpleOrder (Subcomodule k C M)] :
    Representation.IsIrreducible
      (convolutionAction (R := k) (C := C) (M := M)).toMonoidHom := by
  have := nontrivial_of_isSimpleOrder k C M
  refine ⟨fun S ↦ ?_⟩
  let W : Subcomodule k C M := Subcomodule.ofSubmodule S.toSubmodule
    (fun _ hm ↦ S.toSubmodule.coact_mem_range_of_forall_coactComponent_mem
      (fun f x hx ↦ by
        have hfx : convolutionAction (R := k) (C := C) (M := M)
            (WithConv.toConv f) x ∈ S.toSubmodule :=
          S.apply_mem_toSubmodule (WithConv.toConv f) hx
        simpa only [convolutionAction_apply, WithConv.ofConv_toConv,
          ← coactComponent_apply] using hfx) hm)
  have hW : W.toSubmodule = S.toSubmodule := rfl
  rcases eq_bot_or_eq_top W with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    simpa only [hW, Subcomodule.bot_toSubmodule, Subrepresentation.toSubmodule_bot] using
      congrArg Subcomodule.toSubmodule h
  · right
    apply Subrepresentation.toSubmodule_injective
    simpa only [hW, Subcomodule.top_toSubmodule, Subrepresentation.toSubmodule_top] using
      congrArg Subcomodule.toSubmodule h

/-- Over an algebraically closed field, the convolution dual acts as every endomorphism
on a simple comodule, which is automatically finite dimensional. -/
theorem convolutionAction_surjective [IsAlgClosed k] [IsSimpleOrder (Subcomodule k C M)] :
    Function.Surjective (convolutionAction (R := k) (C := C) (M := M)) := by
  have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
  let ρ : Representation k (WithConv (Module.Dual k C)) M :=
    (convolutionAction (R := k) (C := C) (M := M)).toMonoidHom
  intro T
  obtain ⟨a, ha⟩ := ρ.asAlgebraHom_surjective_of_isIrreducible
    isIrreducible_convolutionAction T
  have hfactor : ρ.asAlgebraHom =
      (convolutionAction (R := k) (C := C) (M := M)).comp
        (MonoidAlgebra.lift k (WithConv (Module.Dual k C))
          (WithConv (Module.Dual k C)) (MonoidHom.id _)) := by
    ext f
    simp [ρ]
  rw [hfactor, AlgHom.comp_apply] at ha
  exact ⟨_, ha⟩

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

end TauCeti.Comodule
