/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial.Pullback
import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular

/-!
# Induction from the kernel of a morphism of affine groups

Let `G → Q` be a morphism of affine groups with kernel `N`, and assume that the functions on `G`
invariant under `N` are the functions pulled back from `Q`. This holds when `G → Q` is faithfully
flat, and when it has a section. Then the comodule `O(G/N)` induced from the trivial comodule of
`N` is the regular comodule `O(Q)`.

`TauCeti.HopfIdeal.coinvariants` consists of the functions with `f (g n) = f g`, and the induced
comodule of the functions with `f (n g) = f g`. The antipode exchanges the two conditions, and the
range of a morphism of Hopf algebras is stable under the antipode.

## Main definitions

* `TauCeti.CommHopfAlgCat.IsShortExact.equivInducedTrivial`: for a short exact sequence
  `1 → N → G → Q → 1`, the isomorphism of algebras `O(Q) ≃ O(G/N)`.

## Main results

* `TauCeti.HopfIdeal.one_tmul_mem_inducedTrivial_iff_antipode_mem_coinvariants`: the antipode
  exchanges the induced comodule and the coinvariants.
* `TauCeti.CommHopfAlgCat.one_tmul_mem_inducedTrivial_iff_mem_range`: the elements of the induced
  comodule are the functions pulled back from `Q`.
* `TauCeti.CommHopfAlgCat.IsShortExact.pullbackToInducedTrivial_bijective`: for a short exact
  sequence, the morphism of comodules `O(Q) → O(G/N)` is bijective.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and I.5.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v

namespace HopfIdeal

variable {R H K : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K] [HopfAlgebra R K]

/-- **Coinvariants of a closed subgroup.** If `i : H → K` is surjective, an element `h` is a
coinvariant of its kernel exactly when `(id ⊗ i) (Δ h) = h ⊗ 1`. -/
theorem mem_coinvariants_kerOfSurjective_iff (i : H →ₐc[R] K) (hi : Function.Surjective i)
    {h : H} : h ∈ (kerOfSurjective i hi).coinvariants ↔
      (i.toCoalgHom : H →ₗ[R] K).lTensor H (Coalgebra.comul h) = h ⊗ₜ[R] (1 : K) := by
  let e : (H ⧸ (kerOfSurjective i hi).toIdeal) ≃ₐ[R] K := (kerLiftBialgEquiv i hi).toAlgEquiv
  have he (t : H ⊗[R] H) : Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[R] H) e
      (Algebra.TensorProduct.map (AlgHom.id R H)
        (Ideal.Quotient.mkₐ R (kerOfSurjective i hi).toIdeal) t) =
      (i.toCoalgHom : H →ₗ[R] K).lTensor H t := by
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      have hb : e (Ideal.Quotient.mk (kerOfSurjective i hi).toIdeal b) = i b :=
        (kerLiftBialgEquiv_apply i hi _).trans (kerLiftBialgHom_mk i hi b)
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, Ideal.Quotient.mkₐ_eq_mk]
      exact congrArg (a ⊗ₜ[R] ·) hb
  rw [mem_coinvariants_iff, ← he,
    ← (Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[R] H) e).injective.eq_iff]
  simp

/-- **The antipode exchanges left and right invariant functions.** The tensor `1 ⊗ c` lies in the
comodule induced from the trivial comodule of a closed subgroup exactly when the antipode of `c` is
a coinvariant of the subgroup. -/
theorem one_tmul_mem_inducedTrivial_iff_antipode_mem_coinvariants [Module.Flat R H]
    (i : H →ₐc[R] K) (hi : Function.Surjective i) {c : H} :
    (1 : R) ⊗ₜ[R] c ∈ Comodule.inducedTrivial i ↔
      HopfAlgebra.antipode R c ∈ (kerOfSurjective i hi).coinvariants := by
  rw [mem_coinvariants_kerOfSurjective_iff, Comodule.one_tmul_mem_inducedTrivial_iff]
  have h := GroupLike.antipode_mem_leftWeightSubcomodule_iff (ψ := (1 : GroupLike R K)) (q := i)
    (f := HopfAlgebra.antipode R c)
  rwa [HopfAlgebra.antipode_antipode, GroupLike.mem_leftWeightSubcomodule, inv_one,
    GroupLike.val_one] at h

end HopfIdeal

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} [Module.Flat R G]
variable {p : Q ⟶ G} {i : G ⟶ N}

/-- Let `N` be the kernel of `G → Q`, and assume that every function on `G` invariant under `N` is
pulled back from `Q`. Then `1 ⊗ c` lies in the comodule induced from the trivial comodule of `N`
exactly when `c` is pulled back from `Q`. -/
theorem one_tmul_mem_inducedTrivial_iff_mem_range (hi : Function.Surjective i.hom)
    (hker : HopfIdeal.kerOfSurjective i.hom hi = kernelHopfIdeal p)
    (hp : (kernelHopfIdeal p).coinvariants = p.hom.toAlgHom.range) {c : G} :
    (1 : R) ⊗ₜ[R] c ∈ Comodule.inducedTrivial i.hom ↔ c ∈ Set.range p.hom := by
  rw [HopfIdeal.one_tmul_mem_inducedTrivial_iff_antipode_mem_coinvariants _ hi, hker, hp]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨HopfAlgebra.antipode R x, ?_⟩
    rw [BialgHomClass.map_antipode, ← HopfAlgebra.antipode_antipode (R := R) c]
    exact congrArg _ hx
  · rintro ⟨x, rfl⟩
    exact ⟨HopfAlgebra.antipode R x, BialgHomClass.map_antipode p.hom x⟩

namespace IsShortExact

/-- For a short exact sequence `1 → N → G → Q → 1`, the tensor `1 ⊗ c` lies in the comodule induced
from the trivial comodule of `N` exactly when `c` is pulled back from `Q`. -/
theorem one_tmul_mem_inducedTrivial_iff (h : IsShortExact p i) {c : G} :
    (1 : R) ⊗ₜ[R] c ∈ Comodule.inducedTrivial i.hom ↔ c ∈ Set.range p.hom :=
  one_tmul_mem_inducedTrivial_iff_mem_range h.surjective h.kerOfSurjective_eq_kernelHopfIdeal
    (coinvariants_kernelHopfIdeal_eq_range p h.faithfullyFlat)

/-- For a short exact sequence `1 → N → G → Q → 1`, the morphism of comodules `O(Q) → O(G/N)` is
bijective. -/
theorem pullbackToInducedTrivial_bijective (h : IsShortExact p i) :
    Function.Bijective (Comodule.pullbackToInducedTrivial p.hom i.hom fun x ↦
      h.one_tmul_mem_inducedTrivial_iff.mpr ⟨x, rfl⟩) :=
  Comodule.pullbackToInducedTrivial_bijective h.faithfullyFlat.injective
    fun _ ↦ h.one_tmul_mem_inducedTrivial_iff

/-- **Functions on the quotient.** For a short exact sequence `1 → N → G → Q → 1`, the pullback of
functions is an isomorphism of algebras from `O(Q)` to the algebra `O(G/N)` induced from the
trivial comodule of `N`. -/
noncomputable def equivInducedTrivial (h : IsShortExact p i) :
    Q ≃ₐ[R] Comodule.inducedTrivialSubalgebra i.hom :=
  Comodule.pullbackEquivInducedTrivial (p := p.hom) h.faithfullyFlat.injective
    fun _ ↦ h.one_tmul_mem_inducedTrivial_iff

/-- The isomorphism `O(Q) ≃ O(G/N)` sends `x` to `1 ⊗ p x`. -/
@[simp]
theorem coe_equivInducedTrivial_apply (h : IsShortExact p i) (x : Q) :
    (h.equivInducedTrivial x : R ⊗[R] G) = 1 ⊗ₜ[R] p.hom x :=
  Comodule.coe_pullbackEquivInducedTrivial_apply _ _ x

end IsShortExact

end CommHopfAlgCat

end TauCeti
