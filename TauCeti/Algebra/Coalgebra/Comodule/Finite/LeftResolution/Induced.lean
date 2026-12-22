/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Fixed

/-!
# Left resolutions of representations and restriction to a normal subgroup

Let `f : C → D` be a morphism of Hopf algebras over a commutative ring `R`, with `C` commutative and
flat. For the coordinate rings of affine groups this is a homomorphism `H → G`; think of a subgroup
`H` of `G`. Let `O(G/H)` be the comodule induced from the trivial comodule
(`TauCeti.Comodule.inducedTrivial`), and suppose that it is finite projective over `R`, and that `H`
acts trivially on it, as is the case if `H` is a normal subgroup with finite locally free quotient.
The example to keep in mind is a semidirect product `G = H ⋊ Q` with a finite group `Q`, whose order
need not be invertible in `R`.

This file reduces the construction of left resolutions of representations of `G` with bounded
weights to a statement about `H`. Let `W → V` be a surjection of representations of `H`, where `W`
and `V` are restrictions of representations of `G`. It gives a surjection `W ⊗ O(G/H)^∨ → V` of
representations of `G`. On restriction to `H`, its source is a direct summand of a finite direct sum
of copies of `W`; so if `H` contains a torus, no new weights occur. One then iterates over the
kernels, which are again finite projective over `R`. The resolutions can be infinite, and no
representation has to be semisimple.

For `H` the trivial group, this gives left resolutions by finite direct sums of the dual of the
regular representation of a finite group scheme `G`.

## Main definitions

* `TauCeti.FGComoduleCat.inducedTrivialDual`: the comodule `O(G/H)^∨`.
* `TauCeti.FGComoduleCat.inducedTrivialDualCounitIso`: it is the dual of the regular comodule if `H`
  is trivial.

## Main results

* `TauCeti.FGComoduleCat.exists_surjective_tensor_inducedTrivialDual`: the surjection
  `W ⊗ O(G/H)^∨ → V`.
* `TauCeti.FGComoduleCat.prop_corestrict_tensor_inducedTrivialDual`: properties of the restriction
  to `H` which pass from `W` to `W ⊗ O(G/H)^∨`.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_of_corestrict`: left resolutions of representations
  of `G` whose terms satisfy a condition on their restriction to `H`.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_biproduct_dual_self`: left resolutions by sums of
  the dual regular comodule.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.2 and the proof of Proposition IX.5.1](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.4 and I.3.6.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.Comodule
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u w

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] [Module.Flat R C]

section Cover

variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable [Module.Finite R (inducedTrivial f)] [Module.Projective R (inducedTrivial f)]

attribute [local instance] Comodule.dual in
/-- The dual `O(G/H)^∨` of the comodule induced from the trivial comodule along `f`, as a finite
comodule. -/
noncomputable abbrev inducedTrivialDual : FGComoduleCat.{u, u, u} R C :=
  of (Module.Dual R (inducedTrivial f))

/-- The underlying module of `inducedTrivialDual f` is projective. -/
theorem isProjective_inducedTrivialDual : isProjective R C (inducedTrivialDual f) :=
  (isProjective_iff _).mpr (inferInstanceAs (Module.Projective R (Module.Dual R _)))

attribute [local instance] Comodule.dual Comodule.tensor in
/-- **Covers of representations from covers over a subgroup.** Let `V` and `W` be finite comodules
over `C`, with `V` projective over `R`. If the restriction of `V` along `f` is a quotient of the
restriction of `W`, then `V` is a quotient of `W ⊗ O(G/H)^∨`. -/
theorem exists_surjective_tensor_inducedTrivialDual {V W : FGComoduleCat.{u, u, u} R C}
    [Module.Projective R V]
    (p : (corestrict f.toCoalgHom).obj W ⟶ (corestrict f.toCoalgHom).obj V)
    (hp : Function.Surjective p) :
    ∃ q : W ⊗ inducedTrivialDual f ⟶ V, Function.Surjective q := by
  let _ : Comodule R D W := Corestrict f.toCoalgHom
  let _ : Comodule R D V := Corestrict f.toCoalgHom
  -- The restriction of a bundled comodule has by definition the unbundled restricted coaction.
  let p' : Hom R D W V := p.hom
  exact ⟨ofHom (tensorDualInducedTrivialDesc f p'),
    tensorDualInducedTrivialDesc_surjective f p' hp⟩

end Cover

section Bounded

variable {D : Type w} [Semiring D] [HopfAlgebra R D] (f : C →ₐc[R] D)
variable [Module.Finite R (inducedTrivial f)] [Module.Projective R (inducedTrivial f)]

/-- If `H` acts trivially on `O(G/H)`, then it acts trivially on `O(G/H)^∨`. -/
theorem fixedSubcomodule_corestrict_inducedTrivialDual
    (hf : letI := Corestrict (M := inducedTrivial f) f.toCoalgHom
      fixedSubcomodule R D (inducedTrivial f) = ⊤) :
    fixedSubcomodule R D ((corestrict f.toCoalgHom).obj (inducedTrivialDual f)) = ⊤ :=
  fixedSubcomodule_corestrict_dual_eq_top f hf

variable (hf : letI := Corestrict (M := inducedTrivial f) f.toCoalgHom
  fixedSubcomodule R D (inducedTrivial f) = ⊤)
  (P : ObjectProperty (FGComoduleCat.{u, w, u} R D)) [P.IsClosedUnderFiniteProducts]
  [P.IsClosedUnderSubobjects]

include hf in
/-- Suppose that `H` acts trivially on `O(G/H)`. If the restriction of `W` to `H` has a property
which passes to finite direct sums and to subobjects, then so does the restriction of
`W ⊗ O(G/H)^∨`. -/
theorem prop_corestrict_tensor_inducedTrivialDual {W : FGComoduleCat.{u, u, u} R C}
    (hW : P ((corestrict f.toCoalgHom).obj W)) :
    P ((corestrict f.toCoalgHom).obj (W ⊗ inducedTrivialDual f)) := by
  -- Corestriction does not change the underlying module.
  have : Module.Projective R ((corestrict f.toCoalgHom).obj (inducedTrivialDual f)) :=
    inferInstanceAs (Module.Projective R (Module.Dual R (inducedTrivial f)))
  obtain ⟨ι, _, ⟨r⟩⟩ := exists_nonempty_retract_tensor_biproduct
    (fixedSubcomodule_corestrict_inducedTrivialDual f hf) ((corestrict f.toCoalgHom).obj W)
  let r' := (Retract.ofIso (Functor.Monoidal.μIso (corestrict f.toCoalgHom) W
    (inducedTrivialDual f)).symm).trans r
  exact P.prop_of_mono r'.i (P.prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ hW)

include hf in
/-- **Left resolutions from covers over a normal subgroup.** Let `H` be a subgroup of `G` with
`G/H` finite locally free which acts trivially on the functions on `G/H`, for example a normal
subgroup. Let `P` be a property of representations of `H` which passes to finite direct sums and
subobjects, for example the property that all weights lie in a fixed finite set. Let `𝒲` be a class
of finite projective representations of `G`, and suppose that the restriction to `H` of each finite
projective representation of `G` with property `P` on `H` is an `H`-equivariant quotient of some
`W` in `𝒲` with property `P` on `H`.

Then each finite projective representation `V` of `G` with property `P` on `H` has a left resolution
by finite projective representations of `G` with property `P` on `H`, in any class `𝒲'` which
contains `W ⊗ O(G/H)^∨` for all `W` in `𝒲`. Two cases are of interest: `𝒲'` consists of the
representations isomorphic to such a `W ⊗ O(G/H)^∨`; or `𝒲' = 𝒲` is closed under tensor products
with `O(G/H)^∨`, as are the direct summands of finite direct sums of tensor powers of a
representation which has `O(G/H)^∨` as a direct summand. -/
theorem exists_isLeftResolution_of_corestrict
    (𝒲 𝒲' : ObjectProperty (FGComoduleCat.{u, u, u} R C)) (h𝒲 : 𝒲 ≤ isProjective R C)
    (h𝒲' : ∀ W, 𝒲 W → 𝒲' (W ⊗ inducedTrivialDual f))
    (hcover : ∀ V, isProjective R C V → P ((corestrict f.toCoalgHom).obj V) →
      ∃ W, 𝒲 W ∧ P ((corestrict f.toCoalgHom).obj W) ∧
        ∃ p : (corestrict f.toCoalgHom).obj W ⟶ (corestrict f.toCoalgHom).obj V,
          Function.Surjective p)
    (V : FGComoduleCat.{u, u, u} R C) (hV : isProjective R C V)
    (hPV : P ((corestrict f.toCoalgHom).obj V)) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} R C) ℕ) (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
      ∀ n, 𝒲' (K.X n) ∧ isProjective R C (K.X n) ∧ P ((corestrict f.toCoalgHom).obj (K.X n)) := by
  let T := P.inverseImage (corestrict f.toCoalgHom)
  refine exists_isLeftResolution T (𝒲' ⊓ (isProjective R C ⊓ T)) (fun X Y i hi hY ↦ ?_)
    (fun _ h ↦ h.2) (fun V hV hPV ↦ ?_) V hV hPV
  · have : Mono ((corestrict f.toCoalgHom).map i) := ConcreteCategory.mono_of_injective _ hi
    exact P.prop_of_mono ((corestrict f.toCoalgHom).map i) hY
  · obtain ⟨W, hW, hPW, p, hp⟩ := hcover V hV hPV
    have : Module.Projective R V := (isProjective_iff V).mp hV
    exact ⟨_, ⟨h𝒲' W hW,
      (isProjective R C).prop_tensor (h𝒲 W hW) (isProjective_inducedTrivialDual f),
      prop_corestrict_tensor_inducedTrivialDual f hf P hPW⟩,
      exists_surjective_tensor_inducedTrivialDual f p hp⟩

end Bounded

section Regular

variable [Module.Finite R C] [Module.Projective R C]

attribute [local instance] Comodule.dual

variable (R C) in
/-- For the trivial subgroup, `O(G/H)^∨` is the dual of the regular comodule. -/
noncomputable def inducedTrivialDualCounitIso :
    inducedTrivialDual (Bialgebra.counitBialgHom R C) ≅ of (R := R) (C := C) (Module.Dual R C) :=
  let e : C ≃ₗ[R] inducedTrivial (Bialgebra.counitBialgHom R C) :=
    .ofBijective (selfToInducedTrivial R C).toLinearMap (selfToInducedTrivial_bijective R C)
  isoOfLinearEquiv e.dualMap <| by
    have he : (e.dualMap : Module.Dual R _ →ₗ[R] Module.Dual R C) =
      (selfToInducedTrivial R C).dualMap.toLinearMap := (Hom.dualMap_toLinearMap _).symm
    rw [he]
    exact (selfToInducedTrivial R C).dualMap.map_coact

/-- The comparison `inducedTrivialDualCounitIso` restricts functionals along `c ↦ 1 ⊗ c`. -/
theorem inducedTrivialDualCounitIso_hom_apply
    (φ : Module.Dual R (inducedTrivial (Bialgebra.counitBialgHom R C))) :
    (inducedTrivialDualCounitIso R C).hom φ = φ ∘ₗ (selfToInducedTrivial R C).toLinearMap :=
  (rfl)

/-- **Left resolutions by the regular representation.** Let `C` be a commutative Hopf algebra which
is finite projective over `R`, for example the functions on a finite group `Q`. Then each finite
projective comodule `V` over `C` has a left resolution whose terms are finite direct sums of copies
of the dual of the regular comodule. If `C` is the ring of functions on `Q`, this is the regular
representation `R[Q]`. The order of `Q` need not be invertible in `R`, and the resolution may be
infinite. -/
theorem exists_isLeftResolution_biproduct_dual_self (V : FGComoduleCat.{u, u, u} R C)
    (hV : isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, ∃ (ι : Type) (_ : Finite ι),
        Nonempty (K.X n ≅ ⨁ fun _ : ι ↦ of (R := R) (C := C) (Module.Dual R C)) := by
  let f := Bialgebra.counitBialgHom R C
  let _ := Corestrict (M := inducedTrivial f) f.toCoalgHom
  let 𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R C) := fun W ↦
    IsSumOfUnits W ∧ isProjective R C W
  -- Over the trivial group, any linear map from a finite free module onto `V` is a cover.
  have hcover (V : FGComoduleCat.{u, u, u} R C) : ∃ W, 𝒲 W ∧
      ∃ p : (corestrict f.toCoalgHom).obj W ⟶ (corestrict f.toCoalgHom).obj V,
        Function.Surjective p := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R V
    let _ : Comodule R C (Fin n → R) := Comodule.trivial
    let W : FGComoduleCat.{u, u, u} R C := of (Fin n → R)
    have hW : fixedSubcomodule R C W = ⊤ := fixedSubcomodule_eq_top_iff.mpr trivial_coact_apply
    have : Module.Free R W := inferInstanceAs (Module.Free R (Fin n → R))
    refine ⟨W, ⟨isSumOfUnits_of_fixedSubcomodule_eq_top hW, (isProjective_iff W).mpr inferInstance⟩,
      ofFixed (X := (corestrict f.toCoalgHom).obj W) (Y := (corestrict f.toCoalgHom).obj V)
        (fixedSubcomodule_base_eq_top R _) g fun w ↦ ?_, fun v ↦ ?_⟩
    · rw [fixedSubcomodule_base_eq_top]
      exact Subcomodule.mem_top _
    · obtain ⟨w, rfl⟩ := hg v
      exact ⟨w, ofFixed_apply (X := (corestrict f.toCoalgHom).obj W)
        (Y := (corestrict f.toCoalgHom).obj V) (fixedSubcomodule_base_eq_top R _) g _ w⟩
  -- There is no condition on the restrictions to the trivial group.
  have : (⊤ : ObjectProperty (FGComoduleCat.{u, u, u} R R)).IsClosedUnderFiniteProducts := { }
  -- The tensor product of a sum of units with the dual regular comodule is a sum of copies of it.
  let 𝒲' : ObjectProperty (FGComoduleCat.{u, u, u} R C) := fun Y ↦
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Y ≅ ⨁ fun _ : ι ↦ of (Module.Dual R C))
  have h𝒲' (W : FGComoduleCat.{u, u, u} R C) (hW : 𝒲 W) : 𝒲' (W ⊗ inducedTrivialDual f) := by
    obtain ⟨ι, _, ⟨j⟩⟩ := hW.1.exists_iso_biproduct_tensor (inducedTrivialDual f)
    exact ⟨ι, inferInstance, ⟨j ≪≫ biproduct.mapIso fun _ ↦ inducedTrivialDualCounitIso R C⟩⟩
  obtain ⟨K, ε, hε, hK⟩ := exists_isLeftResolution_of_corestrict f
    (fixedSubcomodule_base_eq_top R (inducedTrivial f)) ⊤ 𝒲 𝒲' (fun W hW ↦ hW.2) h𝒲'
    (fun V _ _ ↦ (hcover V).imp fun _ h ↦ ⟨h.1, trivial, h.2⟩) V hV trivial
  exact ⟨K, ε, hε, fun n ↦ (hK n).1⟩

end Regular

end TauCeti.FGComoduleCat
