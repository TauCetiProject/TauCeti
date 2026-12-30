/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring
import TauCeti.RingTheory.Flat.FaithfullyFlat.LiftBaseChange
import TauCeti.RingTheory.Flat.Hom
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Descent of isomorphisms in a space of linear maps

Let `H` be a space of linear maps `W → V` over a field `k`, with `W` finite-dimensional. Suppose
that over a nonzero commutative `k`-algebra `L` the span of `H` contains an isomorphism
`φ : L ⊗ W ≃ L ⊗ V`. In general `H` need not contain an isomorphism. It does if `φ` identifies the
span of `H` with that of the algebra `A` of all endomorphisms `e` of `W` with `H ∘ e ⊆ H`
(`Submodule.exists_bijective_of_equiv_baseChange`): then `H` and `A` become isomorphic right
`A`-modules over `L`, so they are isomorphic over `k` by the Noether–Deuring theorem, and a
generator of `H` is an isomorphism `W → V`.

## Main definitions

* `Representation.precomp`: for a representation `τ` of `G` on `M`, the representation of `Gᵐᵒᵖ` by
  composition with `τ` on a submodule of `Hom(M, N)` which is stable under it.

## Main results

* `Submodule.exists_bijective_of_equiv_baseChange`: a space of linear maps contains an isomorphism
  if it does so over `L`, under the condition above.

## References

* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Theorem 29.7 (Noether–Deuring).
-/

public section

open TensorProduct

namespace Representation

variable {R G M N : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- For a representation `τ` of `G` on `M` and a submodule `U` of `Hom(M, N)` stable under
composition with the operators `τ g`, the representation of the opposite monoid of `G` on `U` for
which `g` sends `u` to `u ∘ τ g`. -/
def precomp (τ : Representation R G M) (U : Submodule R (M →ₗ[R] N))
    (hU : ∀ g, ∀ u ∈ U, u ∘ₗ τ g ∈ U) : Representation R Gᵐᵒᵖ U where
  toFun g := (LinearMap.lcomp R N (τ g.unop)).restrict (p := U) (q := U) fun u hu ↦ by
    rw [LinearMap.lcomp_apply']
    exact hU _ u hu
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

variable {τ : Representation R G M} {U : Submodule R (M →ₗ[R] N)}
  (hU : ∀ g, ∀ u ∈ U, u ∘ₗ τ g ∈ U)

/-- The opposite of `g` acts on `u` by composition with `τ g`. -/
@[simp]
theorem coe_precomp_apply (g : Gᵐᵒᵖ) (u : U) :
    (τ.precomp U hU g u : M →ₗ[R] N) = u.val ∘ₗ τ g.unop := by
  ext
  simp [precomp]

/-- The map `A ⊗ U → Hom_A(A ⊗ M, A ⊗ N)` turns the scalar extension of the action of `g` on `U`
into composition with the scalar extension of `τ g`. -/
theorem liftBaseChange_baseChange_precomp (A : Type*) [CommSemiring A] [Algebra R A] (g : Gᵐᵒᵖ)
    (x : A ⊗[R] U) :
    (LinearMap.baseChangeHom R A M N ∘ₗ U.subtype).liftBaseChange A
        ((τ.precomp U hU).baseChange A g x) =
      (LinearMap.baseChangeHom R A M N ∘ₗ U.subtype).liftBaseChange A x ∘ₗ
        (τ g.unop).baseChange A := by
  rw [baseChange_apply]
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_comp]
  | tmul a u =>
    ext
    simp

end Representation

namespace Submodule

/-- **Descent of isomorphisms in a space of linear maps.** Let `H` be a space of linear maps
`W → V` over a field `k`, with `W` finite-dimensional, and `E` a set of endomorphisms of `W` with
`H ∘ E ⊆ H`. Suppose that over some nonzero commutative `k`-algebra `L` an isomorphism
`φ : L ⊗ W ≃ L ⊗ V` lies in the span of `H`, and that `φ⁻¹ ∘ h` lies in the span of `E` for every
`h` in `H`. Then `H` contains an isomorphism. -/
theorem exists_bijective_of_equiv_baseChange {k L V W : Type*} [Field k] [CommRing L]
    [Nontrivial L] [Algebra k L] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (H : Submodule k (W →ₗ[k] V)) {E : Set (W →ₗ[k] W)}
    (hE : ∀ h ∈ H, ∀ e ∈ E, h ∘ₗ e ∈ H) (φ : L ⊗[k] W ≃ₗ[L] L ⊗[k] V)
    (hφ : φ.toLinearMap ∈ span L (LinearMap.baseChangeHom k L W V '' H))
    (hφ' : ∀ h ∈ H, φ.symm.toLinearMap ∘ₗ h.baseChange L ∈
      span L (LinearMap.baseChangeHom k L W W '' E)) :
    ∃ h ∈ H, Function.Bijective h := by
  have := Module.finitePresentation_of_projective k W
  -- The algebra `A` of all `e` with `H ∘ e ⊆ H` acts by composition on `A` and on `H`.
  -- Membership in `A` is this condition by definition.
  let A : Subalgebra k (Module.End k W) :=
    { carrier := {e | ∀ h ∈ H, h ∘ₗ e ∈ H}
      mul_mem' := fun ha hb h hh ↦ hb _ (ha h hh)
      add_mem' := fun ha hb h hh ↦ by
        rw [LinearMap.comp_add]
        exact add_mem (ha h hh) (hb h hh)
      algebraMap_mem' := fun c h hh ↦ by
        rw [Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul, LinearMap.comp_id]
        exact H.smul_mem c hh }
  have hA {e} : e ∈ A.toSubmodule ↔ ∀ h ∈ H, h ∘ₗ e ∈ H := Iff.rfl
  let τ : Representation k A.toSubmonoid W := A.toSubmonoid.subtype
  let σ := τ.precomp A.toSubmodule fun a _ hx ↦ A.mul_mem hx a.property
  let ρ := τ.precomp H fun a ↦ hA.1 a.property
  -- Composition with `φ` is an isomorphism between the extensions of scalars of `A` and of `H`.
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_baseChange_of_comp_mem_span (U := A.toSubmodule) φ
    (fun a ha ↦ LinearMap.comp_mem_span_image_baseChangeHom (t := A.toSubmodule)
      (fun h hh a ha ↦ hA.1 ha h hh) hφ (subset_span ⟨a, ha, rfl⟩))
    fun h hh ↦ span_mono (Set.image_mono fun e he ↦ hA.2 fun h hh ↦ hE h hh e he) (hφ' h hh)
  have hj := LinearMap.liftBaseChange_comp_injective H.injective_subtype
    (Module.FinitePresentation.isBaseChange_map k W V L).liftBaseChange_injective
  obtain ⟨θ⟩ := Representation.nonempty_equiv_of_nonempty_equiv_baseChange (L := L) σ ρ
    ⟨.mk Θ fun a ↦ LinearMap.ext fun x ↦ hj <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΘ,
        Representation.liftBaseChange_baseChange_precomp,
        Representation.liftBaseChange_baseChange_precomp, hΘ, LinearMap.comp_assoc]⟩
  -- Every map in `H` factors through the image of the identity, which is therefore surjective.
  let i : A.toSubmodule := ⟨1, A.one_mem⟩
  have hi (u) (hu : u ∈ H) : LinearMap.range u ≤ LinearMap.range (θ i).val := by
    obtain ⟨a, ha : θ a = _⟩ := θ.surjective ⟨u, hu⟩
    have h := Representation.IntertwiningMap.isIntertwining _ _ θ.toIntertwiningMap
      (.op ⟨a.val, a.property⟩) i
    have hai : σ (.op ⟨a.val, a.property⟩) i = a := Subtype.ext <| by
      simp [σ, τ, i, Module.End.one_eq_id]
    rw [Representation.Equiv.coe_toIntertwiningMap, hai, ha] at h
    replace h : u = _ := (congrArg Subtype.val h).trans (Representation.coe_precomp_apply ..)
    rw [h]
    exact LinearMap.range_comp_le_range _ _
  exact ⟨_, (θ i).property, LinearMap.bijective_of_surjective_of_surjective_baseChange L
    (LinearMap.surjective_of_mem_span_image_baseChangeHom hi hφ φ.surjective) _ φ.symm.surjective⟩

end Submodule
