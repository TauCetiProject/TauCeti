/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial.Subalgebra
import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike

/-!
# Functions pulled back from a quotient

Let `p : B → C` and `f : C → D` be morphisms of bialgebras, the pullback of functions along
`G → Q` and the restriction of functions to a subgroup `N` of `G`. If the functions `p x` are
invariant under `N`, then `x ↦ 1 ⊗ p x` is a morphism of `C`-comodules from `O(Q)` to the comodule
`O(G/N)` induced from the trivial one. If `p` is injective and every invariant function is some
`p x`, it is an isomorphism, also of algebras.

## Main definitions

* `TauCeti.Comodule.pullbackToInducedTrivial`: the morphism `O(Q) → O(G/N)`.
* `TauCeti.Comodule.pullbackEquivInducedTrivial`: the same map as an isomorphism of algebras.

## Main results

* `TauCeti.Comodule.pullbackToInducedTrivial_bijective`: the criterion for bijectivity.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and I.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

noncomputable section

variable {R B C D : Type*} [CommRing R] [Semiring B] [Bialgebra R B]
variable [Semiring C] [Bialgebra R C] [Module.Flat R C] [Semiring D] [Bialgebra R D]
variable (p : B →ₐc[R] C) (f : C →ₐc[R] D)

/-- The morphism of comodules `x ↦ 1 ⊗ p x` from `B`, with the coaction of `C` along `p`, to the
comodule induced from the trivial comodule along `f`, if all functions `p x` are invariant. -/
def pullbackToInducedTrivial (h : ∀ x, (1 : R) ⊗ₜ[R] p x ∈ inducedTrivial f) :
    letI := Corestrict (R := R) (M := B) p.toCoalgHom
    Hom R C B (inducedTrivial f) :=
  letI := Corestrict (R := R) (M := B) p.toCoalgHom
  let q : Hom R C B C :=
    { toLinearMap := p.toCoalgHom.toLinearMap
      map_coact := LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, corestrict_coact_apply, instSelf_coact,
          instSelf_coact, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
          LinearMap.id_comp]
        exact CoalgHomClass.map_comp_comul_apply p.toCoalgHom x }
  (inducedGroupLikeInv f.toCoalgHom 1).comp (q.codRestrict _ fun x ↦
    (one_tmul_mem_induced_groupLike_iff f.toCoalgHom (1 : GroupLike R D)).mp (h x))

variable {p f}

@[simp]
theorem coe_pullbackToInducedTrivial_apply (h : ∀ x, (1 : R) ⊗ₜ[R] p x ∈ inducedTrivial f)
    (x : B) : (pullbackToInducedTrivial p f h x : R ⊗[R] C) = 1 ⊗ₜ[R] p x := by
  let _ := Corestrict (R := R) (M := B) p.toCoalgHom
  rw [pullbackToInducedTrivial, Hom.comp_apply, coe_inducedGroupLikeInv_apply,
    Hom.codRestrict_apply]
  -- Both sides are now `1 ⊗ p x`: the first factor of the composite has the function `p`.
  rfl

/-- If `p` is injective and its range is the algebra of invariant functions, then
`x ↦ 1 ⊗ p x` is bijective. -/
theorem pullbackToInducedTrivial_bijective (hp : Function.Injective p)
    (h : ∀ c, (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔ c ∈ Set.range p) :
    Function.Bijective (pullbackToInducedTrivial p f fun x ↦ (h _).mpr ⟨x, rfl⟩) := by
  refine ⟨fun x y hxy ↦ hp ?_, fun t ↦ ?_⟩
  · have h' := congrArg (fun t ↦ TensorProduct.lid R C (Subtype.val t)) hxy
    simpa only [coe_pullbackToInducedTrivial_apply, TensorProduct.lid_tmul, one_smul] using h'
  · obtain ⟨c, hc⟩ := TensorProduct.mk_surjective R C R Function.surjective_id (t : R ⊗[R] C)
    rw [TensorProduct.mk_apply] at hc
    obtain ⟨x, hx⟩ := (h c).mp (hc ▸ t.property)
    exact ⟨x, Subtype.ext (by rw [coe_pullbackToInducedTrivial_apply, hx, hc])⟩

/-- The map `x ↦ 1 ⊗ p x` as a morphism of algebras. -/
private def pullbackAlgHom (h : ∀ x, (1 : R) ⊗ₜ[R] p x ∈ inducedTrivial f) :
    B →ₐ[R] inducedTrivialSubalgebra f :=
  ((Algebra.TensorProduct.includeRight : C →ₐ[R] R ⊗[R] C).comp (p : B →ₐ[R] C)).codRestrict
    (inducedTrivialSubalgebra f) fun x ↦ (mem_inducedTrivialSubalgebra f).mpr (h x)

private theorem coe_pullbackAlgHom_apply (h : ∀ x, (1 : R) ⊗ₜ[R] p x ∈ inducedTrivial f) (x : B) :
    (pullbackAlgHom h x : R ⊗[R] C) = 1 ⊗ₜ[R] p x := by
  rw [pullbackAlgHom, AlgHom.coe_codRestrict, AlgHom.comp_apply,
    Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom]

private theorem pullbackAlgHom_bijective (hp : Function.Injective p)
    (h : ∀ c, (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔ c ∈ Set.range p) :
    Function.Bijective (pullbackAlgHom (p := p) (f := f) fun x ↦ (h _).mpr ⟨x, rfl⟩) := by
  have hbij := pullbackToInducedTrivial_bijective hp h
  refine ⟨fun x y hxy ↦ hbij.1 (Subtype.ext ?_), fun t ↦ ?_⟩
  · have h' := congrArg Subtype.val hxy
    rw [coe_pullbackAlgHom_apply, coe_pullbackAlgHom_apply] at h'
    rw [coe_pullbackToInducedTrivial_apply, coe_pullbackToInducedTrivial_apply, h']
  · obtain ⟨x, hx⟩ := hbij.2 ⟨t, (mem_inducedTrivialSubalgebra f).mp t.property⟩
    exact ⟨x, Subtype.ext ((coe_pullbackAlgHom_apply _ x).trans
      ((coe_pullbackToInducedTrivial_apply _ x).symm.trans (congrArg Subtype.val hx)))⟩

/-- If `p` is injective and its range is the algebra of invariant functions, then
`x ↦ 1 ⊗ p x` is an isomorphism of algebras onto the induced comodule. -/
def pullbackEquivInducedTrivial (hp : Function.Injective p)
    (h : ∀ c, (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔ c ∈ Set.range p) :
    B ≃ₐ[R] inducedTrivialSubalgebra f :=
  AlgEquiv.ofBijective _ (pullbackAlgHom_bijective hp h)

@[simp]
theorem coe_pullbackEquivInducedTrivial_apply (hp : Function.Injective p)
    (h : ∀ c, (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔ c ∈ Set.range p) (x : B) :
    (pullbackEquivInducedTrivial hp h x : R ⊗[R] C) = 1 ⊗ₜ[R] p x := by
  rw [pullbackEquivInducedTrivial, AlgEquiv.coe_ofBijective, coe_pullbackAlgHom_apply]

end

end TauCeti.Comodule
