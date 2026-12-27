/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Translation
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.DiagonalizableGroup
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Centralizer
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Loops in the normalizer of a torus and the extended affine Weyl group

Let `G` be an affine group over an integral domain `k`, and let `T = D(X)` be a closed
diagonalizable subgroup which is its own centralizer, such as a split maximal torus of a reductive
group. Let `N` be its normalizer, `W` its Weyl group and `Y = Hom(X, ℤ)` its group of cocharacters.
This file proves

  `N(k[t, t⁻¹]) / T(k[t]) ≃ Y ⋊ W`  and  `N(k⸨t⸩) / T(k⟦t⟧) ≃ Y ⋊ W`.

In both cases, the class of `t^λ n` corresponds to `(λ, w)`, for a cocharacter `λ` and a point `n`
of `N` over `k` which acts on the characters by `w`
(`BialgHom.polynomialLoopNormalizerQuotientEquiv_mk`, `BialgHom.loopNormalizerQuotientEquiv_mk`).
The inclusion `k[t, t⁻¹] → k⸨t⸩` induces the identity of `Y ⋊ W`. The translations are all
cocharacters of `T`, and not only those of a derived subgroup.

Both groups of loops act on the characters through `W`. A polynomial loop can be evaluated at
`t = 1`. A formal loop in `N` becomes a point over `k⟦t⟧` after multiplication by some `t^λ`, and
can then be evaluated at `t = 0` (`BialgHom.range_universalNormalizerCharacterHom_laurentSeries`).

If `k` has a nonzero nilpotent element `ε`, then the statements fail already for `𝔾ₘ`, because
`1 + ε t⁻¹` is not a power of `t` times a unit of `k⟦t⟧`.

## Main definitions

* `BialgHom.polynomialLoopNormalizerQuotientEquiv`: the isomorphism
  `N(k[t, t⁻¹]) / T(k[t]) ≃ Y ⋊ W`.
* `BialgHom.loopNormalizerQuotientEquiv`: the isomorphism `N(k⸨t⸩) / T(k⟦t⟧) ≃ Y ⋊ W`.

## Main results

* `BialgHom.coe_cocharacterPoint_genericUnit` and `BialgHom.coe_cocharacterPoint_unitX`: the
  translation by `λ` is the point `λ(t)`, that is, the loop `t^λ`.
* `BialgHom.exists_mul_loopPoint_mem_mrange`: every formal loop in `N` over an integral domain `R`
  becomes a point over `R⟦t⟧` after multiplication by some `t^λ`. Here `k` can be any commutative
  ring.
* `BialgHom.range_universalNormalizerCharacterHom_laurentSeries`: formal loops in `N` act on the
  characters through the Weyl group.
* `BialgHom.polynomialLoopNormalizerQuotientEquiv_mk` and
  `BialgHom.loopNormalizerQuotientEquiv_mk`: the class of `t^λ n` corresponds to `(λ, w)`.
* `BialgHom.polynomialLoopNormalizerQuotientEquiv_mk_of_mapDomain_eq` and
  `BialgHom.loopNormalizerQuotientEquiv_mk_of_mapDomain_eq`: the class of a loop `t` in `T`
  corresponds to the translation by the order of `t`.
* `BialgHom.loopNormalizerQuotientEquiv_mapValue_toLaurentSeriesAlgHom`: the inclusion
  `k[t, t⁻¹] → k⸨t⸩` induces the identity of `Y ⋊ W`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv
open scoped LaurentPolynomial LaurentSeries Polynomial PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in
-- `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace BialgHom

noncomputable section

universe u

/-! The following private lemmas restate a hypothesis of `normalizerQuotientTranslationEquiv` for
the homomorphisms of algebras `Polynomial.toLaurentAlg` and `HahnSeries.ofPowerSeriesAlg`. -/

section Units

variable {k : Type u} [CommRing k] [IsDomain k]

private theorem ker_unitOrderHom_eq_range_toLaurentAlg :
    (LaurentPolynomial.unitOrderHom k).ker =
      (Units.map (Polynomial.toLaurentAlg (R := k) : k[X] →* k[T;T⁻¹])).range := by
  have h : (Polynomial.toLaurentAlg (R := k) : k[X] →* k[T;T⁻¹]) = Polynomial.toLaurent (R := k) :=
    MonoidHom.ext fun p ↦ by simp
  rw [LaurentPolynomial.ker_unitOrderHom, h]

private theorem ker_unitOrderHom_eq_range_ofPowerSeriesAlg :
    (LaurentSeries.unitOrderHom k).ker =
      (Units.map ((HahnSeries.ofPowerSeriesAlg ℤ k : k⟦X⟧ →ₐ[k] k⸨X⸩) : k⟦X⟧ →* k⸨X⸩)).range := by
  have h : ((HahnSeries.ofPowerSeriesAlg ℤ k : k⟦X⟧ →ₐ[k] k⸨X⸩) : k⟦X⟧ →* k⸨X⸩) =
      HahnSeries.ofPowerSeries ℤ k := MonoidHom.ext fun p ↦ by simp
  rw [LaurentSeries.ker_unitOrderHom, h]

end Units

variable {k H X : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)

/-- The translation of a cocharacter `λ` by the unit `T` of `k[T;T⁻¹]` is the generic point of
`λ`. -/
theorem coe_cocharacterPoint_genericUnit (ψ : X →* Multiplicative ℤ) :
    (cocharacterPoint (B := .of k k[T;T⁻¹]) π (LaurentPolynomial.genericUnit k) ψ :
        WithConv (H →ₐ[k] k[T;T⁻¹])) = Cocharacter.genericPoint k (π.cocharacter ψ) :=
  (coe_cocharacterPoint _ _).trans (Cocharacter.genericPoint_eq_pointsHom _).symm

/-- The translation of a cocharacter `λ` by the unit `t` of `k⸨t⸩` is the loop `t^λ`. -/
theorem coe_cocharacterPoint_unitX (ψ : X →* Multiplicative ℤ) :
    (cocharacterPoint (B := .of k k⸨X⸩) π LaurentSeries.unitX ψ : WithConv (H →ₐ[k] k⸨X⸩)) =
      Cocharacter.loopPoint k (π.cocharacter ψ) :=
  (coe_cocharacterPoint _ _).trans (Cocharacter.loopPoint_def k _).symm

section Extension

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The identity `n (t^ψ s) t^(-ψ) = n s` for a loop `n` in `G` and a loop `s` in `T`. -/
private theorem mul_mapDomain_loopPoint_mul_mul_loopPoint_inv (n : WithConv (H →ₐ[k] R⸨X⸩))
    (ψ : X →* Multiplicative ℤ) (s : WithConv (MonoidAlgebra k X →ₐ[k] R⸨X⸩)) :
    n * π.mapDomain
        (Cocharacter.loopPoint R ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ) * s) *
      Cocharacter.loopPoint R (π.cocharacter ψ⁻¹) = n * π.mapDomain s := by
  rw [← cocharacter_id_comp π ψ⁻¹, ← Cocharacter.mapDomain_loopPoint, mul_assoc, ← map_mul,
    mul_right_comm, ← loopPoint_cocharacter_mul, mul_inv_cancel, loopPoint_cocharacter_one, one_mul]

/-- **Loops in the normalizer extend to the disc after a translation.** Let `R` be an integral
domain over `k`. If `T` is its own centralizer, then for every loop `n(t)` over `R` in its
normalizer there is a cocharacter `ψ` such that `n(t) t^ψ` is a point over `R⟦t⟧`.

For the proof, the loops `n(t)` and `n(s)` over `R⸨s⸩⸨t⸩` act on the characters in the same way, so
they differ by a loop in `T`, that is, by a cocharacter and a point over `R⸨s⸩⟦t⟧`. Moreover
`R⸨t⸩ ∩ R⸨s⸩⟦t⟧ = R⟦t⟧`. -/
theorem exists_mul_loopPoint_mem_mrange [IsDomain R]
    (hZ : centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π hπ)
    (n : π.universalNormalizerPoints (.of k R⸨X⸩)) :
    ∃ ψ : X →* Multiplicative ℤ,
      (n : WithConv (H →ₐ[k] R⸨X⸩)) * Cocharacter.loopPoint R (π.cocharacter ψ) ∈
        MonoidHom.mrange (AlgHom.mapValue (H := H)
          (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩)) := by
  -- The loops `n(t)` and `n(s)` over `R⸨s⸩⸨t⸩`. The second one is constant in `t`.
  let C : R →ₐ[k] R⸨X⸩ := IsScalarTower.toAlgHom k R R⸨X⸩
  let φ : R⸨X⸩ →ₐ[k] R⸨X⸩⸨X⸩ := HahnSeries.mapAlgHom C
  let c : R⸨X⸩ →ₐ[k] R⸨X⸩⟦X⟧ := IsScalarTower.toAlgHom k R⸨X⸩ R⸨X⸩⟦X⟧
  let i : R⸨X⸩⟦X⟧ →ₐ[k] R⸨X⸩⸨X⸩ := HahnSeries.ofPowerSeriesAlg ℤ k
  let N (f : R⸨X⸩ →ₐ[k] R⸨X⸩⸨X⸩) : π.universalNormalizerPoints (.of k R⸨X⸩⸨X⸩) :=
    ⟨AlgHom.mapValue f n, mapValue_mem_universalNormalizerPoints π (A := .of k R⸨X⸩)
      (B := .of k R⸨X⸩⸨X⸩) f n.property⟩
  -- They act on the characters in the same way, so they differ by a loop `t^ψ p` in the torus.
  obtain ⟨τ, hτ⟩ := exists_mapDomain_eq_of_universalNormalizerCharacterHom_eq_one hπ hZ
    (n := (N (i.comp c))⁻¹ * N φ) <| by
      rw [map_mul, map_inv, inv_mul_eq_one,
        universalNormalizerCharacterHom_mapValue (B := .of k R⸨X⸩) (C := .of k R⸨X⸩⸨X⸩) hπ,
        universalNormalizerCharacterHom_mapValue (B := .of k R⸨X⸩) (C := .of k R⸨X⸩⸨X⸩) hπ]
  -- The type is stated with `R⸨s⸩⸨t⸩` in place of the carrier of `.of k R⸨s⸩⸨t⸩`.
  have hn : AlgHom.mapValue φ (n : WithConv (H →ₐ[k] R⸨X⸩)) =
      AlgHom.mapValue (i.comp c) n * π.mapDomain τ := (eq_inv_mul_iff_mul_eq.mp hτ).symm
  obtain ⟨ψ, p, rfl⟩ := exists_eq_loopPoint_mul τ
  refine ⟨ψ⁻¹, (AlgHom.mem_mrange_mapValue_iff HahnSeries.ofPowerSeriesAlg_injective).mpr
    fun x ↦ ?_⟩
  -- Hence `n(t) t^(-ψ)` is a point over `R⸨s⸩⟦t⟧`.
  have h : AlgHom.mapValue φ ((n : WithConv (H →ₐ[k] R⸨X⸩)) *
      Cocharacter.loopPoint R (π.cocharacter ψ⁻¹)) =
        AlgHom.mapValue i (AlgHom.mapValue c n * π.mapDomain p) := by
    rw [map_mul, hn, Cocharacter.mapValue_loopPoint, mul_mapDomain_loopPoint_mul_mul_loopPoint_inv,
      map_mul, AlgHom.mapValue_mapValue, mapDomain_mapValue_apply]
  -- Its values are Laurent series over `R`, so they are power series over `R`.
  have hx := congrArg (fun g ↦ g.ofConv x) h
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, φ, i,
    HahnSeries.coe_ofPowerSeriesAlg] at hx
  have hC : Function.Injective C := by
    simpa [Function.Injective, C, HahnSeries.algebraMap_apply] using
      HahnSeries.C_injective (Γ := ℤ) (R := R)
  rw [AlgHom.mem_range', HahnSeries.coe_ofPowerSeriesAlg,
    LaurentSeries.mem_range_ofPowerSeries_iff_zero_le_order,
    ← HahnSeries.order_mapAlgHom_of_injective _ hC, hx]
  exact LaurentSeries.mem_range_ofPowerSeries_iff_zero_le_order.mp ⟨_, rfl⟩

end Extension

variable [IsDomain k]

/-- The points of `T` over `k[t]` are normal in the points over `k[t, t⁻¹]` of its normalizer. This
is an instance because `normal_integralTorusPoints` is not found for this algebra. -/
instance normal_integralTorusPoints_toLaurentAlg :
    (integralTorusPoints (B := .of k k[T;T⁻¹]) hπ (Polynomial.toLaurentAlg (R := k))).Normal :=
  normal_integralTorusPoints hπ _

/-- The points of `T` over `k⟦t⟧` are normal in the points over `k⸨t⸩` of its normalizer. This
is an instance because `normal_integralTorusPoints` is not found for this algebra. -/
instance normal_integralTorusPoints_ofPowerSeriesAlg :
    (integralTorusPoints (B := .of k k⸨X⸩) hπ (HahnSeries.ofPowerSeriesAlg ℤ k)).Normal :=
  normal_integralTorusPoints hπ _

variable (hZ : centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π hπ)

/-- **Polynomial loops in the normalizer of a torus.** If the closed diagonalizable subgroup
`T = D(X)` is its own centralizer, then the points over `k[t, t⁻¹]` of its normalizer, modulo the
points of `T` over `k[t]`, are the semidirect product `Y ⋊ W` of the cocharacters of `T` by the Weyl
group. This is `BialgHom.normalizerQuotientTranslationEquiv` for `k[t] → k[t, t⁻¹]`. The class of
`t^λ n` corresponds to `(λ, w)`, see `BialgHom.polynomialLoopNormalizerQuotientEquiv_mk`. -/
def polynomialLoopNormalizerQuotientEquiv :
    π.universalNormalizerPoints (.of k k[T;T⁻¹]) ⧸
        integralTorusPoints (B := .of k k[T;T⁻¹]) hπ (Polynomial.toLaurentAlg (R := k)) ≃*
      (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
        weylGroup π hπ :=
  normalizerQuotientTranslationEquiv hπ (B := .of k k[T;T⁻¹])
    (i := Polynomial.toLaurentAlg (R := k)) Polynomial.toLaurentAlg_injective
    ker_unitOrderHom_eq_range_toLaurentAlg hZ
    (LaurentPolynomial.unitOrderHom_genericUnit k)
    (range_universalNormalizerCharacterHom_of_algHom hπ (.of k k[T;T⁻¹])
      (laurentEval (R := k) (1 : kˣ)))

/-- The element `(λ, w)` corresponds to the class of `t^λ n`, for every point `n` over `k` of the
normalizer which acts on the characters by `w`. -/
theorem polynomialLoopNormalizerQuotientEquiv_symm_apply (ψ : X →* Multiplicative ℤ)
    {w : weylGroup π hπ} {g : normalizerPoints π hπ} (hg : normalizerCharacterHom π hπ g = w) :
    (polynomialLoopNormalizerQuotientEquiv hπ hZ).symm ⟨ψ, w⟩ =
      ((cocharacterPoint (B := .of k k[T;T⁻¹]) π (LaurentPolynomial.genericUnit k) ψ *
          constantNormalizerPoint hπ (.of k k[T;T⁻¹]) g :
        π.universalNormalizerPoints (.of k k[T;T⁻¹])) : _ ⧸ _) := by
  rw [polynomialLoopNormalizerQuotientEquiv,
    normalizerQuotientTranslationEquiv_symm_apply _ _ _ _ _ _ ψ hg]

/-- **The class of `t^λ n`.** If a point `n` over `k` of the normalizer acts on the characters by
`w`, then the class of the polynomial loop `t^λ n` corresponds to `(λ, w)`. -/
theorem polynomialLoopNormalizerQuotientEquiv_mk {n : π.universalNormalizerPoints (.of k k[T;T⁻¹])}
    {ψ : X →* Multiplicative ℤ} {w : weylGroup π hπ} {g : normalizerPoints π hπ}
    (hn : (n : WithConv (H →ₐ[k] k[T;T⁻¹])) = Cocharacter.genericPoint k (π.cocharacter ψ) *
      AlgHom.mapValue (Algebra.ofId k k[T;T⁻¹]) g)
    (hg : normalizerCharacterHom π hπ g = w) :
    polynomialLoopNormalizerQuotientEquiv hπ hZ (n : _ ⧸ _) = ⟨ψ, w⟩ := by
  obtain rfl : n = cocharacterPoint (B := .of k k[T;T⁻¹]) π (LaurentPolynomial.genericUnit k) ψ *
      constantNormalizerPoint hπ (.of k k[T;T⁻¹]) g := Subtype.ext <| by
    rw [hn, Subgroup.coe_mul, coe_cocharacterPoint_genericUnit, coe_constantNormalizerPoint]
  rw [← MulEquiv.eq_symm_apply, polynomialLoopNormalizerQuotientEquiv_symm_apply hπ hZ ψ hg]

-- The `simp` lemmas on the two equivalences are `simp↓` lemmas, because `simp` replaces the carrier
-- of `.of k k[T;T⁻¹]` by `k[T;T⁻¹]` in subterms, after which their left-hand sides do not match.
/-- The class of the polynomial loop `t^λ` corresponds to the translation by `λ`. -/
@[simp↓]
theorem polynomialLoopNormalizerQuotientEquiv_cocharacterPoint (ψ : X →* Multiplicative ℤ) :
    polynomialLoopNormalizerQuotientEquiv hπ hZ
        (cocharacterPoint (B := .of k k[T;T⁻¹]) π (LaurentPolynomial.genericUnit k) ψ : _ ⧸ _) =
      SemidirectProduct.inl ψ := by
  rw [polynomialLoopNormalizerQuotientEquiv, normalizerQuotientTranslationEquiv_cocharacterPoint]

/-- The class of a point `n` over `k` of the normalizer corresponds to its action on the characters,
as an element of the Weyl group. -/
@[simp↓]
theorem polynomialLoopNormalizerQuotientEquiv_constantNormalizerPoint
    (g : normalizerPoints π hπ) :
    polynomialLoopNormalizerQuotientEquiv hπ hZ (constantNormalizerPoint hπ (.of k k[T;T⁻¹]) g : _ ⧸ _) =
      SemidirectProduct.inr ⟨normalizerCharacterHom π hπ g,
        (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mpr ⟨g, rfl⟩⟩ := by
  rw [polynomialLoopNormalizerQuotientEquiv, normalizerQuotientTranslationEquiv_constantNormalizerPoint]

/-- The component in the Weyl group is the action on the characters. -/
@[simp↓]
theorem coe_right_polynomialLoopNormalizerQuotientEquiv
    (q : π.universalNormalizerPoints (.of k k[T;T⁻¹]) ⧸
      integralTorusPoints (B := .of k k[T;T⁻¹]) hπ (Polynomial.toLaurentAlg (R := k))) :
    ((polynomialLoopNormalizerQuotientEquiv hπ hZ q).right : MulAut X) =
      quotientCharacterHom (B := .of k k[T;T⁻¹]) hπ (Polynomial.toLaurentAlg (R := k)) q := by
  rw [polynomialLoopNormalizerQuotientEquiv, coe_right_normalizerQuotientTranslationEquiv]

/-- The class of a polynomial loop `t` in `T` corresponds to the translation by the cocharacter
which sends a character `χ` to the order of `t χ`. -/
theorem polynomialLoopNormalizerQuotientEquiv_mk_of_mapDomain_eq
    {n : π.universalNormalizerPoints (.of k k[T;T⁻¹])}
    {t : WithConv (MonoidAlgebra k X →ₐ[k] k[T;T⁻¹])} (hn : π.mapDomain t = n) :
    polynomialLoopNormalizerQuotientEquiv hπ hZ (n : _ ⧸ _) =
      SemidirectProduct.inl ((LaurentPolynomial.unitOrderHom k).comp (pointsMulEquiv t)) := by
  rw [polynomialLoopNormalizerQuotientEquiv,
    normalizerQuotientTranslationEquiv_mk_of_mapDomain_eq _ _ _ _ _ _ hn]

include hZ in
/-- **The Weyl group for formal loops.** If `T` is its own centralizer, then the points over `k⸨t⸩`
of its normalizer act on the characters through the Weyl group: after multiplication by some loop
`t^ψ`, which acts trivially, such a point extends to `k⟦t⟧` and can be evaluated at `t = 0`. -/
theorem range_universalNormalizerCharacterHom_laurentSeries :
    (universalNormalizerCharacterHom hπ (.of k k⸨X⸩)).range = weylGroup π hπ := by
  refine le_antisymm ?_ (weylGroup_le_range_universalNormalizerCharacterHom hπ (.of k k⸨X⸩))
  rintro _ ⟨n, rfl⟩
  obtain ⟨ψ, n₀, hn₀⟩ := exists_mul_loopPoint_mem_mrange hπ hZ n
  have h := conjugatesBy_inv_universalNormalizerCharacterHom hπ
    (n * cocharacterPoint (B := .of k k⸨X⸩) π LaurentSeries.unitX ψ)
  rw [map_mul, universalNormalizerCharacterHom_cocharacterPoint, mul_one, Subgroup.coe_mul,
    coe_cocharacterPoint_unitX, ← hn₀, ← map_inv,
    conjugatesBy_mapValue_iff HahnSeries.ofPowerSeriesAlg_injective] at h
  exact (mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr
    ⟨_, h.mapValue (PowerSeries.constantCoeffAlgHom k)⟩

/-- **Formal loops in the normalizer of a torus.** If the closed diagonalizable subgroup `T = D(X)`
is its own centralizer, then the points over `k⸨t⸩` of its normalizer, modulo the points of `T` over
`k⟦t⟧`, are the semidirect product `Y ⋊ W` of the cocharacters of `T` by the Weyl group. This is
`BialgHom.normalizerQuotientTranslationEquiv` for `k⟦t⟧ → k⸨t⸩`. The class of `t^λ n` corresponds to
`(λ, w)`, see `BialgHom.loopNormalizerQuotientEquiv_mk`. -/
def loopNormalizerQuotientEquiv :
    π.universalNormalizerPoints (.of k k⸨X⸩) ⧸
        integralTorusPoints (B := .of k k⸨X⸩) hπ (HahnSeries.ofPowerSeriesAlg ℤ k) ≃*
      (X →* Multiplicative ℤ) ⋊[(weylGroup π hπ).subtype.dualAction (Multiplicative ℤ)]
        weylGroup π hπ :=
  normalizerQuotientTranslationEquiv hπ (B := .of k k⸨X⸩)
    (i := HahnSeries.ofPowerSeriesAlg ℤ k) HahnSeries.ofPowerSeriesAlg_injective
    ker_unitOrderHom_eq_range_ofPowerSeriesAlg hZ (LaurentSeries.unitOrderHom_unitX k)
    (range_universalNormalizerCharacterHom_laurentSeries hπ hZ)

/-- The element `(λ, w)` corresponds to the class of `t^λ n`, for every point `n` over `k` of the
normalizer which acts on the characters by `w`. -/
theorem loopNormalizerQuotientEquiv_symm_apply (ψ : X →* Multiplicative ℤ)
    {w : weylGroup π hπ} {g : normalizerPoints π hπ} (hg : normalizerCharacterHom π hπ g = w) :
    (loopNormalizerQuotientEquiv hπ hZ).symm ⟨ψ, w⟩ =
      ((cocharacterPoint (B := .of k k⸨X⸩) π LaurentSeries.unitX ψ *
          constantNormalizerPoint hπ (.of k k⸨X⸩) g :
        π.universalNormalizerPoints (.of k k⸨X⸩)) : _ ⧸ _) := by
  rw [loopNormalizerQuotientEquiv,
    normalizerQuotientTranslationEquiv_symm_apply _ _ _ _ _ _ ψ hg]

/-- **The class of `t^λ n`.** If a point `n` over `k` of the normalizer acts on the characters by
`w`, then the class of the loop `t^λ n` corresponds to `(λ, w)`. -/
theorem loopNormalizerQuotientEquiv_mk {n : π.universalNormalizerPoints (.of k k⸨X⸩)}
    {ψ : X →* Multiplicative ℤ} {w : weylGroup π hπ} {g : normalizerPoints π hπ}
    (hn : (n : WithConv (H →ₐ[k] k⸨X⸩)) = Cocharacter.loopPoint k (π.cocharacter ψ) *
      AlgHom.mapValue (Algebra.ofId k k⸨X⸩) g)
    (hg : normalizerCharacterHom π hπ g = w) :
    loopNormalizerQuotientEquiv hπ hZ (n : _ ⧸ _) = ⟨ψ, w⟩ := by
  obtain rfl : n = cocharacterPoint (B := .of k k⸨X⸩) π LaurentSeries.unitX ψ *
      constantNormalizerPoint hπ (.of k k⸨X⸩) g := Subtype.ext <| by
    rw [hn, Subgroup.coe_mul, coe_cocharacterPoint_unitX, coe_constantNormalizerPoint]
  rw [← MulEquiv.eq_symm_apply, loopNormalizerQuotientEquiv_symm_apply hπ hZ ψ hg]

/-- The class of the loop `t^λ` corresponds to the translation by `λ`. -/
@[simp↓]
theorem loopNormalizerQuotientEquiv_cocharacterPoint (ψ : X →* Multiplicative ℤ) :
    loopNormalizerQuotientEquiv hπ hZ
        (cocharacterPoint (B := .of k k⸨X⸩) π LaurentSeries.unitX ψ : _ ⧸ _) =
      SemidirectProduct.inl ψ := by
  rw [loopNormalizerQuotientEquiv, normalizerQuotientTranslationEquiv_cocharacterPoint]

/-- The class of a point `n` over `k` of the normalizer corresponds to its action on the characters,
as an element of the Weyl group. -/
@[simp↓]
theorem loopNormalizerQuotientEquiv_constantNormalizerPoint
    (g : normalizerPoints π hπ) :
    loopNormalizerQuotientEquiv hπ hZ (constantNormalizerPoint hπ (.of k k⸨X⸩) g : _ ⧸ _) =
      SemidirectProduct.inr ⟨normalizerCharacterHom π hπ g,
        (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mpr ⟨g, rfl⟩⟩ := by
  rw [loopNormalizerQuotientEquiv, normalizerQuotientTranslationEquiv_constantNormalizerPoint]

/-- The component in the Weyl group is the action on the characters. -/
@[simp↓]
theorem coe_right_loopNormalizerQuotientEquiv
    (q : π.universalNormalizerPoints (.of k k⸨X⸩) ⧸
      integralTorusPoints (B := .of k k⸨X⸩) hπ (HahnSeries.ofPowerSeriesAlg ℤ k)) :
    ((loopNormalizerQuotientEquiv hπ hZ q).right : MulAut X) =
      quotientCharacterHom (B := .of k k⸨X⸩) hπ (HahnSeries.ofPowerSeriesAlg ℤ k) q := by
  rw [loopNormalizerQuotientEquiv, coe_right_normalizerQuotientTranslationEquiv]

/-- The class of a loop `t` in `T` corresponds to the translation by its order
`TauCeti.DiagonalizableGroup.loopOrder`, the cocharacter which sends a character `χ` to the order of
`t χ`. -/
theorem loopNormalizerQuotientEquiv_mk_of_mapDomain_eq
    {n : π.universalNormalizerPoints (.of k k⸨X⸩)}
    {t : WithConv (MonoidAlgebra k X →ₐ[k] k⸨X⸩)} (hn : π.mapDomain t = n) :
    loopNormalizerQuotientEquiv hπ hZ (n : _ ⧸ _) =
      SemidirectProduct.inl (loopOrder k X k t) := by
  rw [loopNormalizerQuotientEquiv,
    normalizerQuotientTranslationEquiv_mk_of_mapDomain_eq _ _ _ _ _ _ hn]
  exact congrArg _ (MonoidHom.ext fun χ ↦ by simp)

/-- **The coefficient inclusion is the identity of `Y ⋊ W`.** A polynomial loop in the normalizer
and the formal loop which it defines correspond to the same element of `Y ⋊ W`. -/
theorem loopNormalizerQuotientEquiv_mapValue_toLaurentSeriesAlgHom
    (n : π.universalNormalizerPoints (.of k k[T;T⁻¹])) :
    loopNormalizerQuotientEquiv hπ hZ
        ((⟨AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k) n,
          mapValue_mem_universalNormalizerPoints π (A := .of k k[T;T⁻¹]) (B := .of k k⸨X⸩) _
            n.property⟩ : π.universalNormalizerPoints (.of k k⸨X⸩)) : _ ⧸ _) =
      polynomialLoopNormalizerQuotientEquiv hπ hZ (n : _ ⧸ _) := by
  rw [loopNormalizerQuotientEquiv, polynomialLoopNormalizerQuotientEquiv]
  exact normalizerQuotientTranslationEquiv_mapValue (B := .of k k[T;T⁻¹]) (B' := .of k k⸨X⸩) hπ
    (i := Polynomial.toLaurentAlg (R := k)) (i' := HahnSeries.ofPowerSeriesAlg ℤ k)
    _ _ hZ _ _ _ _ _ _ (LaurentPolynomial.toLaurentSeriesAlgHom k)
    ((Polynomial.coeToPowerSeries.algHom k).restrictScalars k)
    (AlgHom.ext fun p ↦ by simp [LaurentPolynomial.toLaurentSeries_toLaurent])
    (Units.ext (by simp [LaurentPolynomial.toLaurentSeries_T])) n

/-- The diagonal torus of `GLₙ` over an integral domain is its own centralizer. Hence the points of
its normalizer over `k[t, t⁻¹]`, modulo the diagonal matrices over `k[t]`, are `Y ⋊ W`. -/
example (n : ℕ) :
    Nonempty
      ((GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := n)).hom.universalNormalizerPoints
          (.of k k[T;T⁻¹]) ⧸
        integralTorusPoints (B := .of k k[T;T⁻¹])
          (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)
          (Polynomial.toLaurentAlg (R := k)) ≃*
      (Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ) ⋊[(weylGroup _
          (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)).subtype.dualAction
            (Multiplicative ℤ)]
        weylGroup _ (GeneralLinear.diagonalTorusCoordinateMap_surjective k n)) :=
  ⟨polynomialLoopNormalizerQuotientEquiv _ <| by
    rw [GeneralLinear.centralizerHopfIdeal_diagonalTorusCoordinateMap,
      GeneralLinear.diagonalTorusDefiningIdeal_eq_ker]⟩

end

end BialgHom
