/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Free
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Dual
import Mathlib.Basic.Finite.Sigma
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Left resolutions by duals of finite subcoalgebras of a Hopf algebra

Let `H` be a Hopf algebra with antipode `S` over a commutative ring `R`, and let `i : E → H` be a
coalgebra map from a coalgebra which is finite and projective over `R`. Then `E` is a comodule over
`H` by `e ↦ ∑ e₍₁₎ ⊗ i(e₍₂₎)`. If `H` is the coordinate ring of a group scheme `G` and `i` is
injective, this is a finite subrepresentation of the representation of `G` on its functions by
right translation. The dual `E^∨` is the free comodule of rank one over the coalgebra `Coop E`,
which maps to `H` by `S ∘ i` (`CoalgHom.corestrictFreeOneIso`).

Suppose in addition that `H` is flat over `R`. Then a finite projective representation `V` of `G`
whose matrix coefficients lie in `S(E)` has a left resolution, in general infinite, by finite direct
sums of copies of `E^∨`. If `E` is the product of finitely many coalgebras `E j`, then `E^∨` is the
direct sum of the `(E j)^∨` (`TauCeti.FGComoduleCat.dualCorestrictPiIso`), so the terms are finite
direct sums of the `(E j)^∨`.

## Main declarations

* `TauCeti.FGComoduleCat.exists_isLeftResolution_biproduct_dualCorestrict`: the resolutions.
* `TauCeti.FGComoduleCat.exists_fg_forall_exists_isLeftResolution_biproduct_dualCorestrict`: the
  same if `S` is bijective, with a condition on the image of `E`: there is a finitely generated
  submodule of `H`, depending only on the comodule, such that the resolutions exist whenever `i` is
  injective and its image contains this submodule.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_biproduct_dual_self_of_bijective_antipode`: if `H`
  is finite and projective over `R` and `S` is bijective, left resolutions by sums of the dual
  regular comodule.
* `TauCeti.FGComoduleCat.exists_isLeftResolution_biproduct_dual_self`: the case of commutative `H`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §IX.2 and the proof of Proposition IX.5.1, for the use of such resolutions.
* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] {H : Type w} [Semiring H] [HopfAlgebra R H]

/-- **Left resolutions by duals of subcoalgebras.** Let `H` be a flat Hopf algebra with antipode
`S`, and let `i j : E j → H` be a finite family of maps from finite projective coalgebras, with
induced map `i` from their product to `H`, such that `S ∘ i` is injective. If `S` is injective, for
example if `H` is commutative, it suffices that `i` is injective
(`CoalgHom.antipodeComp_injective`). Let `V` be a finite projective `H`-comodule whose coaction
takes values in `V ⊗ S(i(∏ E j))`. Then `V` has a left resolution, in general infinite, whose terms
are finite direct sums of duals of the comodules `E j`. -/
theorem exists_isLeftResolution_biproduct_dualCorestrict [Module.Flat R H] {J : Type} [Fintype J]
    [DecidableEq J] {E : J → Type v} [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)]
    [∀ j, Coalgebra R (E j)] [∀ j, Module.Finite R (E j)] [∀ j, Module.Projective R (E j)]
    (i : ∀ j, E j →ₗc[R] H) (hi : Function.Injective (Pi.coalgHomDesc i).antipodeComp)
    (V : FGComoduleCat.{u, w, max u v} R H) (hV : isProjective R H V)
    (h : ∀ v : V, Comodule.coact (R := R) (C := H) v ∈
      LinearMap.range ((Pi.coalgHomDesc i).antipodeComp.toLinearMap.lTensor V)) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, w, max u v} R H) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, ∃ (ι : Type) (_ : Finite ι) (d : ι → J),
        Nonempty (K.X n ≅ ⨁ fun x ↦ (i (d x)).dualCorestrict) := by
  obtain ⟨K, ε, hε, hK⟩ :=
    (Pi.coalgHomDesc i).antipodeComp.exists_isLeftResolution_biproduct_corestrict_freeOne hi V hV h
  refine ⟨K, ε, hε, fun n ↦ ?_⟩
  obtain ⟨ι, _, ⟨e⟩⟩ := hK n
  exact ⟨Σ _ : ι, J, inferInstance, fun x ↦ x.2, ⟨e ≪≫ biproduct.mapIso (fun _ ↦
    CoalgHom.corestrictFreeOneIso _ ≪≫ dualCorestrictPiIso i) ≪≫
      biproductBiproductIso _ fun _ j ↦ (i j).dualCorestrict⟩⟩

/-- **Left resolutions from the coefficients of a comodule.** Let `V` be a finite projective
comodule over a flat Hopf algebra `H` whose antipode is bijective, for example a commutative one.
There is a finitely generated submodule `P` of `H` with the following property. If a finite family
of maps `i j : E j → H` from finite projective coalgebras induces an injective map from the product
of the `E j`, and `P` lies in the range of that map, then `V` has a left resolution, in general
infinite, whose terms are finite direct sums of duals of the comodules `E j`. -/
theorem exists_fg_forall_exists_isLeftResolution_biproduct_dualCorestrict [Module.Flat R H]
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (V : FGComoduleCat.{u, w, max u v} R H) (hV : isProjective R H V) :
    ∃ P : Submodule R H, P.FG ∧ ∀ {J : Type} [Fintype J] [DecidableEq J] {E : J → Type v}
      [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)] [∀ j, Coalgebra R (E j)]
      [∀ j, Module.Finite R (E j)] [∀ j, Module.Projective R (E j)] (i : ∀ j, E j →ₗc[R] H),
      Function.Injective (Pi.coalgHomDesc i) →
        P ≤ LinearMap.range (Pi.coalgHomDesc i).toLinearMap →
          ∃ (K : ChainComplex (FGComoduleCat.{u, w, max u v} R H) ℕ) (ε : K.X 0 ⟶ V),
            IsLeftResolution ε ∧ ∀ n, ∃ (ι : Type) (_ : Finite ι) (d : ι → J),
              Nonempty (K.X n ≅ ⨁ fun x ↦ (i (d x)).dualCorestrict) := by
  obtain ⟨Q, hQ, hVQ⟩ :=
    (Comodule.coact (R := R) (C := H) (M := V)).exists_fg_forall_mem_range_lTensor
  let S := LinearEquiv.ofBijective (HopfAlgebra.antipode R : H →ₗ[R] H) hS
  refine ⟨Q.map S.symm.toLinearMap, hQ.map _, fun i hi h ↦ ?_⟩
  -- The coefficients of `V` lie in `Q`, so they are antipodes of values of `i`.
  have hQi : Q ≤ LinearMap.range (Pi.coalgHomDesc i).antipodeComp.toLinearMap := fun f hf ↦ by
    obtain ⟨p, hp⟩ := h ⟨f, hf, rfl⟩
    exact ⟨Coop.mk p, (CoalgHom.antipodeComp_apply _ _).trans <|
      (congrArg S hp).trans (S.apply_symm_apply f)⟩
  exact exists_isLeftResolution_biproduct_dualCorestrict i
    (CoalgHom.antipodeComp_injective hS.1 hi) V hV fun v ↦
      TensorProduct.range_map_mono le_rfl (Q.range_subtype.trans_le hQi) (hVQ v)

section Self

attribute [local instance] Comodule.dual

/-- **Left resolutions by the dual regular comodule.** Let `C` be a Hopf algebra which is finite
projective over `R` and whose antipode is bijective. Then each finite projective comodule `V` over
`C` has a left resolution, in general infinite, whose terms are finite direct sums of copies of the
dual of the regular comodule. For commutative `C` see `exists_isLeftResolution_biproduct_dual_self`;
the antipode is also bijective if `C` is cocommutative, for example the group algebra of a finite
group, or if `R` is a field. -/
theorem exists_isLeftResolution_biproduct_dual_self_of_bijective_antipode {C : Type w} [Semiring C]
    [HopfAlgebra R C] [Module.Finite R C] [Module.Projective R C]
    (hS : Function.Bijective (HopfAlgebra.antipode R : C →ₗ[R] C))
    (V : FGComoduleCat.{u, w, max u w} R C) (hV : isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, w, max u w} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, ∃ (ι : Type) (_ : Finite ι),
        Nonempty (K.X n ≅ ⨁ fun _ : ι ↦ of (R := R) (C := C) (Module.Dual R C)) := by
  -- The dual regular comodule is the dual of `C`, regarded as a comodule along the identity of `C`.
  -- By `CoalgHom.corestrictFreeOneIso` this is the free comodule of rank one over `Coop C`,
  -- regarded as a comodule along the antipode.
  let i := CoalgHom.id R C
  have hi : Comodule.Corestrict (M := C) i = Comodule.instSelf R C :=
    Comodule.ext ((Comodule.corestrict_coact i).trans Comodule.corestrictCoact_id)
  -- By definition, `dual R C (of C)` is `of (Module.Dual R C)`.
  let j : (corestrict i.antipodeComp).obj (freeOne R (Coop C)) ≅ dual R C (of C) :=
    hi ▸ i.corestrictFreeOneIso
  have hsurj : Function.Surjective i.antipodeComp.toLinearMap := fun c ↦
    (hS.2 c).imp' Coop.mk fun a ha ↦ by simpa [i] using ha
  obtain ⟨K, ε, hε, hK⟩ := i.antipodeComp.exists_isLeftResolution_biproduct_corestrict_freeOne
    (CoalgHom.antipodeComp_injective hS.1 Function.injective_id) V hV
      fun v ↦ LinearMap.lTensor_surjective V hsurj _
  exact ⟨K, ε, hε, fun n ↦ (hK n).imp fun _ ↦ Exists.imp fun _ ⟨e⟩ ↦
    ⟨e ≪≫ biproduct.mapIso fun _ ↦ j⟩⟩

/-- **Left resolutions by the regular representation.** Let `C` be a commutative Hopf algebra which
is finite projective over `R`, for example the functions on a finite group `Q`. Then each finite
projective comodule `V` over `C` has a left resolution whose terms are finite direct sums of copies
of the dual of the regular comodule. If `C` is the ring of functions on `Q`, this is the regular
representation `R[Q]`. The order of `Q` need not be invertible in `R`, and the resolution may be
infinite. -/
theorem exists_isLeftResolution_biproduct_dual_self {C : Type w} [CommSemiring C] [HopfAlgebra R C]
    [Module.Finite R C] [Module.Projective R C] (V : FGComoduleCat.{u, w, max u w} R C)
    (hV : isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, w, max u w} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ ∀ n, ∃ (ι : Type) (_ : Finite ι),
        Nonempty (K.X n ≅ ⨁ fun _ : ι ↦ of (R := R) (C := C) (Module.Dual R C)) :=
  exists_isLeftResolution_biproduct_dual_self_of_bijective_antipode
    (Function.Involutive.bijective HopfAlgebra.antipode_antipode) V hV

end Self

end TauCeti.FGComoduleCat
