/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Simple
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Character
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TwistedCharacter
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.FixedWeylGroup
import TauCeti.LinearAlgebra.Trace.Submodule

/-!
# Twisted class functions from highest weights, and surjectivity of the twisted restriction

Let `G = Spec H` be a smooth connected affine group over a field `k`, with a homomorphism
`D(X) → G` from a diagonalizable group and a cocharacter `ψ` of `D(X)` whose centralizer in `G` is
contained in `D(X)`. Let `σ` be an endomorphism of `G` that is injective on functions and acts on
`D(X)` through an endomorphism `f` of `X` preserving `ψ`.

Let `L` be a simple representation of `G` with a highest weight vector `v` of weight `x`, and
suppose that `f x = x`. The twist of `L` by `σ` is again simple and has `v` as a highest weight
vector of weight `x`. So there is an endomorphism `F` of `L` with `F ∘ g = σ(g) ∘ F` and `F v = v`,
and the function `g ↦ tr(g ∘ F)` is a twisted class function. On `D(X)` its coefficient at `x` is
`1`, and its other characters pair with `ψ` to smaller integers than `x` does.

For the torus of a based root datum and an automorphism `g` of this datum, take `ψ = 2ρ^∨`. Every
weight fixed by `g` is conjugate to a dominant one by an element of the Weyl group that commutes
with `g`, so an induction on the pairing with `2ρ^∨` proves that the twisted Chevalley restriction
map is surjective. Two hypotheses remain: each dominant weight fixed by `g` is a highest weight of
some representation, and each element of the Weyl group that commutes with `g` has a rational
representative fixed by `σ`. The second is not automatic. It fails for the conjugation of `GL₂` by a
diagonal matrix that is not scalar, which acts trivially on the diagonal torus.

## Main results

* `BialgHom.IsHighestWeightVector.exists_rTensor_comp_coact_eq`: the endomorphism `F`.
* `BialgHom.IsHighestWeight.exists_mem_twistedClassFunctions`: a twisted class function with a given
  leading character.
* `BialgHom.twistedClassFunctionsRestrict_surjective_of_rootDatum`: surjectivity of the twisted
  Chevalley restriction map.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6,
  for the case `σ = 1`.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup TauCeti.Cocharacter

namespace BialgHom

universe u w

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {σ : H →ₐc[k] H}

/-! ### Twisted class functions with a given leading character -/

section Leading

variable {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
  {x : X} {f : X →* X}

/-- **A highest weight vector of `σ`-fixed weight extends to an intertwiner with the twist.** Let
`L` be a simple representation with a highest weight vector `v` of weight `x`, and let `σ` act on
`D(X)` through `f`, where `f x = x` and `f` preserves `ψ`. Then there is an endomorphism `F` of `L`
with `F ∘ g = σ(g) ∘ F` for all points `g` of `G`, and `F v = v`. -/
theorem IsHighestWeightVector.exists_rTensor_comp_coact_eq {L : Type*} [AddCommGroup L]
    [Module k L] [Comodule k H L] [IsSimpleOrder (Subcomodule k H L)]
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
    (hσi : Function.Injective σ) (hψf : ψ.comp f = ψ)
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) (hx : f x = x) {v : L}
    (hv : π.IsHighestWeightVector ψ x v) :
    ∃ F : Module.End k L, F.rTensor H ∘ₗ Comodule.coact (R := k) (C := H) (M := L) =
      Comodule.corestrictCoact (M := L) σ.toCoalgHom ∘ₗ F ∧ F v = v := by
  have hv' := IsHighestWeightVector.corestrict hσ (hψf.symm ▸ hv)
  rw [hx] at hv'
  -- The twist of `L` by `σ` is simple, since `σ` has a linear retraction.
  obtain ⟨r, hr⟩ := σ.toCoalgHom.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hσi)
  have hL := (Subcomodule.corestrictOrderIsoOfSplit (V := L) σ.toCoalgHom r hr).symm.isSimpleOrder
  -- The target is `L` with the twisted coaction, which instance search would not choose.
  obtain ⟨⟨F, hF⟩, -, hFv⟩ := @IsHighestWeightVector.exists_bijective_apply_eq k H _ _ _ X _ π ψ _ _
    L L _ _ _ _ _ _ (Comodule.Corestrict σ.toCoalgHom) x hL hψ v v hv hv'
  exact ⟨F, hF, hFv⟩

/-- **A twisted class function with a given leading character.** Suppose that `σ` acts on `D(X)`
through `f`, which preserves `ψ`, and that `x` is a highest weight of a representation of `G` with
`f x = x`. Then there is a twisted class function whose restriction to `D(X)` has coefficient `1` at
`x`, and whose other characters `y` satisfy `⟨y, ψ⟩ < ⟨x, ψ⟩`. -/
theorem IsHighestWeight.exists_mem_twistedClassFunctions {V : Type*} [AddCommGroup V]
    [Module k V] [Comodule k H V]
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
    (hσi : Function.Injective σ) (hψf : ψ.comp f = ψ)
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) (hx : f x = x)
    (hV : π.IsHighestWeight ψ V x) :
    ∃ p ∈ twistedClassFunctions σ, (π p).coeff x = 1 ∧
      ∀ y, y ≠ x → (π p).coeff y ≠ 0 → pairing y ψ < pairing x ψ := by
  obtain ⟨N, K, hL, hN⟩ := hV.exists_isSimpleOrder_subquotient
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hN
  obtain ⟨F, hF, hFv⟩ := hv.exists_rTensor_comp_coact_eq hσ hσi hψf hψ hx
  have := Comodule.finite_of_isSimpleOrder (R := k) (C := H) (M := N ⧸ K.toSubmodule)
  let _ : Comodule k (MonoidAlgebra k X) (N ⧸ K.toSubmodule) := Comodule.Corestrict π.toCoalgHom
  -- The coefficient at `y` is the trace of `F` followed by the projection to the `y`-weight space.
  have hc (y : X) : (π (Comodule.twistedCharacter k H (N ⧸ K.toSubmodule) F)).coeff y =
      LinearMap.trace k _ (Comodule.weightProj k X (N ⧸ K.toSubmodule) y ∘ₗ F) := by
    rw [← F.coeff_twistedCharacter]
    exact congrArg (·.coeff y) (π.toCoalgHom.twistedCharacter_corestrict F).symm
  refine ⟨_, Comodule.twistedCharacter_mem_twistedClassFunctions hF, ?_, fun y hyx hy ↦ ?_⟩
  · -- The highest weight space is the line through `v`.
    rw [hc]
    refine LinearMap.trace_eq_one_of_range_le_span_singleton hv.ne_zero ?_
      ((LinearMap.range_comp_le_range _ _).trans ?_)
    · rw [LinearMap.comp_apply, hFv]
      exact Comodule.weightProj_of_mem
        ((weightSpace_eq_comoduleWeightSpace _ _ _).le hv.mem_weightSpace)
    · rw [Comodule.range_weightProj, ← weightSpace_eq_comoduleWeightSpace,
        hv.weightSpace_eq_span_singleton hψ (Subcomodule.cyclic_eq_top_of_ne_zero hv.ne_zero)]
  · refine hN.pairing_lt hψ hyx fun h0 ↦ hy ?_
    rw [weightSpace_eq_comoduleWeightSpace, ← Comodule.range_weightProj,
      LinearMap.range_eq_bot] at h0
    rw [hc, h0, LinearMap.zero_comp, map_zero]

end Leading

/-! ### Surjectivity for the torus of a based root datum -/

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

/-- **Surjectivity of the twisted Chevalley restriction map.** Let `P` be a root datum with base
`b` and character lattice `M`, and let the torus `D(M) → G` contain the centralizer of its
cocharacter `2ρ^∨`. Let `σ` be an endomorphism of `G`, injective on functions, that acts on `D(M)`
through an automorphism `g` of `P` preserving `b`. Suppose that

* every element of the Weyl group of `P` that commutes with `g` is induced by a rational point of
  `G` fixed by `σ`;
* every dominant weight fixed by `g` is a highest weight of some representation of `G`.

Then every element of `k[M ^ g]` that is invariant under the Weyl group of the fixed points of `σ`
is the restriction of a twisted class function. -/
theorem twistedClassFunctionsRestrict_surjective_of_rootDatum (b : P.Base) {g : P.Aut}
    (hg : g ∈ b.basedAut) {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
    {f : Multiplicative M →* Multiplicative M}
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π) (hσi : Function.Injective σ)
    (hf : ∀ m : M, f (.ofAdd m) = .ofAdd (g • m))
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter (P.twoWeylCocharacter b)))
    (hW : ∀ w ∈ P.fixedWeylGroup g, MulDistribMulAction.toMulAut P.Aut (Multiplicative M) w ∈
      weylGroupOfFixedPoints σ π)
    (hrep : ∀ m ∈ P.dominantChamber b, g • m = m →
      ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V),
        π.IsHighestWeight (P.twoWeylCocharacter b) V (.ofAdd m)) :
    Function.Surjective (twistedClassFunctionsRestrict π hσ) := by
  have hfix {x : Multiplicative M} : f x = x ↔ g • x.toAdd = x.toAdd := by
    rw [← ofAdd_toAdd x, hf, Multiplicative.ofAdd.injective.eq_iff, toAdd_ofAdd]
  refine twistedClassFunctionsRestrict_surjective π hσ
    (ht := fun x ↦ pairing x (P.twoWeylCocharacter b))
    (Δ := Multiplicative.toAdd ⁻¹' P.dominantChamber b) (fun x hx ↦ ?_)
    (fun x hx _ ↦ P.pairing_ofAdd_twoWeylCocharacter_nonneg b hx) fun x hx hfx ↦ ?_
  · obtain ⟨w, hw, hwx⟩ := RootPairing.exists_forall_commute_and_smul_mem_dominantChamber b x.toAdd
    exact ⟨_, hW w (RootPairing.mem_fixedWeylGroup_iff.mpr (hw g hg (hfix.mp hx))), hwx⟩
  · obtain ⟨V, _, _, _, hV⟩ := hrep _ hx (hfix.mp hfx)
    refine hV.exists_mem_twistedClassFunctions hσ hσi ?_ hψ hfx
    refine MonoidHom.ext fun y ↦ Multiplicative.toAdd.injective ?_
    have h := P.pairing_ofAdd_smul_twoWeylCocharacter_of_mem_basedAut b hg y.toAdd
    rwa [← hf, ofAdd_toAdd, pairing_def, pairing_def] at h

end BialgHom
