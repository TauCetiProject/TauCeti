/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Gauge
import TauCeti.LinearAlgebra.RootSystem.Base.Basic

/-!
# Torus normalization of opers for adjoint root data

Let `T → G` be a homomorphism from the split torus of a root datum `P` with a base `b`, as in
`TauCeti.Algebra.AlgebraicGroup.Oper.Basic`. An oper `A = ∑ᵢ ψᵢ fᵢ + v` on the trivial torsor, with
`v ∈ 𝔟 ⊗ B`, is _normalized_ when all `ψᵢ` are `1`, that is when it has the form

```text
A = f + v,   f = ∑ᵢ fᵢ,   v ∈ 𝔟 ⊗ B.
```

In terms of `Derivation.HasOperSymbol` this says that `A` has symbol `1`. A gauge transformation by
a point `t` of the torus `T` multiplies `ψᵢ` by `αᵢ(t)⁻¹`, so it normalizes `A` exactly when
`αᵢ(t) = ψᵢ` for every simple root `αᵢ`. Suppose that the root datum `P` is adjoint, that is, its
roots span the character lattice of `T`. Then the simple roots form a basis of this lattice and
these equations have exactly one solution `t`. Consequently:

* every oper is gauge equivalent to a normalized one, by a unique point of the torus;
* a gauge transformation in `T(B) N(B)` relating two normalized opers lies in `N(B)`, so that opers
  modulo `T(B) N(B)` are the same as normalized opers modulo `N(B)`.

The hypothesis is about `P` and not about `G`. It holds when `G` is split reductive of adjoint type,
`T → G` is the inclusion of a split maximal torus and `P` is the root datum of `(G, T)`. For other
homomorphisms `T → G` it does not follow from `G` being of adjoint type: the diagonal torus of `SL₂`
maps to the adjoint group `PGL₂`, but the roots of `SL₂` do not span its character lattice.

In general the normalizing points are the solutions of `αᵢ(t) = ψᵢ`
(`Derivation.HasOperSymbol.hasOperSymbol_one_pointGauge_mapDomain_iff`), which need not exist and
need not be unique. For `SL₂` there is one simple root `α`, with `α(t) = t²`, and the equation asks
for a square root of `ψ`.

## Main results

* `Derivation.HasOperSymbol.hasOperSymbol_one_pointGauge_mapDomain_iff`: when a point of the torus
  normalizes a connection.
* `Derivation.IsOper.existsUnique_hasOperSymbol_one`: for an adjoint root datum, exactly one
  point of the torus normalizes an oper.
* `Derivation.HasOperSymbol.hasOperSymbol_one_pointGauge_iff_mem_unipotent`: the gauge
  transformations between normalized connections are the unipotent ones.
* `Derivation.exists_pointGauge_eq_iff_of_hasOperSymbol_one`: gauge equivalence of normalized
  connections is gauge equivalence under `N(B)`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.2, equations (4.2-1) and (4.2-2).
-/

public section

namespace Derivation

open TauCeti RootPairing WithConv

universe u v w x

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra R B] (D : Derivation R B B)
  {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- A point `t` of the torus normalizes a connection with symbol `ψ` exactly when `αᵢ(t) = ψᵢ` for
every simple root `αᵢ`. The root datum need not be adjoint. -/
theorem HasOperSymbol.hasOperSymbol_one_pointGauge_mapDomain_iff {ψ : b.support → B}
    (h : HasOperSymbol e A ψ) (t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B)) :
    HasOperSymbol e (D.pointGauge (BialgHom.mapDomain π t) A) 1 ↔
      ∀ i : b.support,
        (DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd (P.root i)) : B) =
          ψ i := by
  have ht := h.pointGauge_mapDomain D t
  refine ⟨fun h1 i ↦ ?_, fun hψ ↦ ?_⟩
  · have hi := congrFun (ht.unique h1) i
    rw [Pi.one_apply, Units.inv_mul_eq_one] at hi
    exact hi
  · convert ht using 1
    funext i
    rw [Pi.one_apply, ← hψ i, Units.inv_mul]

/-- **Torus normalization of opers for adjoint root data.** If the roots span the character lattice
of the torus, then for every oper there is exactly one point of the torus whose gauge transformation
brings it to the form `f + v` with `f = ∑ᵢ fᵢ` and `v ∈ 𝔟 ⊗ B`. -/
theorem IsOper.existsUnique_hasOperSymbol_one (hspan : P.rootSpan ℤ = ⊤) (h : IsOper e A) :
    ∃! t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B),
      HasOperSymbol e (D.pointGauge (BialgHom.mapDomain π t) A) 1 := by
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).mp h
  simp only [hψ.hasOperSymbol_one_pointGauge_mapDomain_iff D, Units.val_inj,
    ← DiagonalizableGroup.pointsMulEquiv_apply]
  obtain ⟨χ, hχ, huniq⟩ := b.existsUnique_monoidHom_apply_ofAdd_root hspan ψ
  let f := DiagonalizableGroup.pointsMulEquiv (R := R) (A := B) (G := Multiplicative M)
  exact ⟨f.symm χ, fun i ↦ by rw [f.apply_symm_apply, hχ i],
    fun t ht ↦ f.eq_symm_apply.mpr (huniq _ ht)⟩

/-- **The gauge transformations between normalized connections are unipotent**, for an adjoint root
datum: an element of `T(B) N(B)` carries a given normalized connection to a normalized one exactly
when it lies in `N(B) = U_G(2ρ^∨)(B)`. -/
theorem HasOperSymbol.hasOperSymbol_one_pointGauge_iff_mem_unipotent (hspan : P.rootSpan ℤ = ⊤)
    (h : HasOperSymbol e A 1) {g : WithConv (H →ₐ[R] B)}
    (hg : g ∈ π.operGaugeGroup b B) :
    HasOperSymbol e (D.pointGauge g A) 1 ↔
      g ∈ Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)) := by
  have hodd (χ : Multiplicative M)
      (hχ : DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1) :
      Derivation.adjointWeightSpace π χ = ⊥ :=
    π.adjointWeightSpace_eq_bot_of_rootSpan_eq_top_of_odd_pairing hspan
      (by rw [hχ]; decide)
  refine ⟨fun h1 ↦ ?_, h.pointGauge_of_mem_unipotent D hodd⟩
  obtain ⟨t, u, hu, rfl⟩ := BialgHom.mem_operGaugeGroup_iff.mp hg
  have hA := h.pointGauge_of_mem_unipotent D hodd hu
  rw [D.pointGauge_mul] at h1
  have hA1 : IsOper e (D.pointGauge u A) := hA.isOper_iff.mpr fun _ ↦ isUnit_one
  have ht : t = 1 := (hA1.existsUnique_hasOperSymbol_one D hspan).unique h1 <| by
    rwa [map_one, D.pointGauge_one]
  rwa [ht, map_one, one_mul]

/-- **Normalized connections are gauge equivalent under `T(B) N(B)` exactly when they are gauge
equivalent under `N(B)`**, for an adjoint root datum. Together with
`Derivation.IsOper.existsUnique_hasOperSymbol_one` this identifies opers on the trivial torsor
modulo `T(B) N(B)` with normalized ones modulo `N(B)`. -/
theorem exists_pointGauge_eq_iff_of_hasOperSymbol_one (hspan : P.rootSpan ℤ = ⊤)
    (h : HasOperSymbol e A 1) (h' : HasOperSymbol e A' 1) :
    (∃ g ∈ π.operGaugeGroup b B, D.pointGauge g A = A') ↔
      ∃ u ∈ Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)),
        D.pointGauge u A = A' := by
  refine ⟨?_, fun ⟨u, hu, hA⟩ ↦ ⟨u, BialgHom.unipotent_le_operGaugeGroup hu, hA⟩⟩
  rintro ⟨g, hg, rfl⟩
  exact ⟨g, (h.hasOperSymbol_one_pointGauge_iff_mem_unipotent D hspan hg).mp h', rfl⟩

end Derivation
