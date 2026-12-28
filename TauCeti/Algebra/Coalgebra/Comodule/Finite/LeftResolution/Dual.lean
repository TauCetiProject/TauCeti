/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Free
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Dual
import Mathlib.Basic.Finite.Sigma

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

end TauCeti.FGComoduleCat
