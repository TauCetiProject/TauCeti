/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.GaloisModule
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Exact
import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact

/-!
# Short exact sequences of tori and their cocharacters

Let `Z → T' → T` be morphisms of tori over a field `k` with absolute Galois group `Γ`. They form a
short exact sequence `1 → Z → T' → T → 1` if and only if the sequence of cocharacter lattices
`0 → X_*(Z) → X_*(T') → X_*(T) → 0` is exact. For cocharacters it matters that the kernel `Z` is a
torus: for the kernel `μ_n` of `x ↦ x ^ n` on `𝔾ₘ` the map on cocharacters is multiplication by
`n`, which is not surjective.

In that case the lattices form a short exact sequence of discrete `Γ`-modules. So for a subgroup
`J` of `Γ` every `J`-invariant cocharacter of `T` lifts to a `J`-invariant cocharacter of `T'` as
soon as the continuous cohomology group `H¹(J, X_*(Z))` vanishes.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.cocharacterDiscreteShortExact`: the short exact sequence of discrete
  `Γ`-modules `0 → X_*(Z) → X_*(T') → X_*(T) → 0`.

## Main results

* `TauCeti.TorusCommHopfAlgCat.isShortExact_iff_cocharacterMap`: exactness of tori is exactness on
  cocharacters.
* `TauCeti.TorusCommHopfAlgCat.exists_cocharacterMap_eq_of_subsingleton_H1`: lifting invariant
  cocharacters.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  proof of Lemma 2.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorems 12.9 and 12.23.
-/

public section

open CategoryTheory

namespace TauCeti.TorusCommHopfAlgCat

universe u

open MultiplicativeTypeCommHopfAlgCat

variable {k : Type u} [Field k] {T T' Z : TorusCommHopfAlgCat k}

/-- Morphisms of tori `Z → T' → T` form a short exact sequence exactly when their cocharacter
lattices form a short exact sequence `0 → X_*(Z) → X_*(T') → X_*(T) → 0`. -/
theorem isShortExact_iff_cocharacterMap (p : T ⟶ T') (i : T' ⟶ Z) :
    CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom ↔
      Function.Injective (cocharacterMap (toMultiplicativeTypeMap i)) ∧
        Function.Exact (cocharacterMap (toMultiplicativeTypeMap i))
          (cocharacterMap (toMultiplicativeTypeMap p)) ∧
        Function.Surjective (cocharacterMap (toMultiplicativeTypeMap p)) := by
  have := additiveCharacterGroup_module_free T
  have := additiveCharacterGroup_module_free T'
  have := additiveCharacterGroup_module_free Z
  rw [(toMultiplicativeTypeCommHopfAlgCat T).property.isShortExact_iff_additiveCharacterMap
    (toMultiplicativeTypeCommHopfAlgCat T').property
    (toMultiplicativeTypeCommHopfAlgCat Z).property, ← LinearMap.shortExact_dualMap_iff]
  -- The maps on cocharacters are the transposes of the maps on characters.
  have hladder {S S' : TorusCommHopfAlgCat k} (f : S ⟶ S') :
      (CommHopfAlgCat.additiveCharacterMap f.hom.hom).dualMap ∘ₗ
          (cocharacterLatticeLinearEquivDual
            (toMultiplicativeTypeCommHopfAlgCat S')).toLinearMap =
        (cocharacterLatticeLinearEquivDual
            (toMultiplicativeTypeCommHopfAlgCat S)).toLinearMap ∘ₗ
          cocharacterMap (toMultiplicativeTypeMap f) :=
    LinearMap.ext fun y ↦ LinearMap.ext fun x ↦
      (cocharacterLatticeLinearEquivDual_cocharacterMap_apply (toMultiplicativeTypeMap f) y x).symm
  have hcoe {S S' : TorusCommHopfAlgCat k} (f : S ⟶ S') := congrArg DFunLike.coe (hladder f)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] at hcoe
  refine and_congr ?_ (and_congr
    (Function.Exact.iff_of_ladder_linearEquiv (hladder i) (hladder p)) ?_)
  · rw [← EquivLike.injective_comp (cocharacterLatticeLinearEquivDual _), hcoe,
      EquivLike.comp_injective]
  · rw [← EquivLike.surjective_comp (cocharacterLatticeLinearEquivDual _), hcoe,
      EquivLike.comp_surjective]

/-- The short exact sequence of discrete modules `0 → X_*(Z) → X_*(T') → X_*(T) → 0` over the
absolute Galois group attached to a short exact sequence of tori `1 → Z → T' → T → 1`. -/
noncomputable def cocharacterDiscreteShortExact {p : T ⟶ T'} {i : T' ⟶ Z}
    (h : CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom) :
    ContCohomology.DiscreteShortExact (Field.absoluteGaloisGroup k)
      (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat Z))
      (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T'))
      (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) where
  incl := (cocharacterMap (toMultiplicativeTypeMap i)).toAddMonoidHom
  proj := (cocharacterMap (toMultiplicativeTypeMap p)).toAddMonoidHom
  incl_equivariant := cocharacterMap_smul (toMultiplicativeTypeMap i)
  proj_equivariant := cocharacterMap_smul (toMultiplicativeTypeMap p)
  incl_injective := ((isShortExact_iff_cocharacterMap p i).1 h).1
  proj_surjective := ((isShortExact_iff_cocharacterMap p i).1 h).2.2
  exact := ((isShortExact_iff_cocharacterMap p i).1 h).2.1

/-- The inclusion in `cocharacterDiscreteShortExact` is the map induced by `Z → T'`. -/
@[simp]
theorem cocharacterDiscreteShortExact_incl_apply {p : T ⟶ T'} {i : T' ⟶ Z}
    (h : CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom)
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat Z)) :
    (cocharacterDiscreteShortExact h).incl y = cocharacterMap (toMultiplicativeTypeMap i) y :=
  (rfl)

/-- The projection in `cocharacterDiscreteShortExact` is the map induced by `T' → T`. -/
@[simp]
theorem cocharacterDiscreteShortExact_proj_apply {p : T ⟶ T'} {i : T' ⟶ Z}
    (h : CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom)
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T')) :
    (cocharacterDiscreteShortExact h).proj y = cocharacterMap (toMultiplicativeTypeMap p) y :=
  (rfl)

/-- **Lifting invariant cocharacters.** Let `1 → Z → T' → T → 1` be a short exact sequence of tori
and `J` a subgroup of the absolute Galois group with `H¹(J, X_*(Z)) = 0` in continuous cohomology.
Then every `J`-invariant cocharacter of `T` is the image of a `J`-invariant cocharacter of `T'`. -/
theorem exists_cocharacterMap_eq_of_subsingleton_H1 {p : T ⟶ T'} {i : T' ⟶ Z}
    (h : CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom)
    (J : Subgroup (Field.absoluteGaloisGroup k))
    [Subsingleton (ContCohomology.H1 J
      (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat Z)))]
    {y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)} (hy : ∀ σ ∈ J, σ • y = y) :
    ∃ x : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T'),
      (∀ σ ∈ J, σ • x = x) ∧ cocharacterMap (toMultiplicativeTypeMap p) x = y := by
  obtain ⟨x, hx⟩ := ((cocharacterDiscreteShortExact h).restrict J)
    |>.explicitCoeff0_surjective_of_subsingleton ⟨y, fun σ ↦ hy σ σ.property⟩
  refine ⟨x, fun σ hσ ↦ x.property ⟨σ, hσ⟩, ?_⟩
  simpa only [ContCohomology.coe_explicitCoeff0,
    ContCohomology.DiscreteShortExact.projDistribMulActionHom_apply,
    ContCohomology.DiscreteShortExact.restrict_proj, cocharacterDiscreteShortExact_proj_apply]
    using congrArg Subtype.val hx

end TauCeti.TorusCommHopfAlgCat
