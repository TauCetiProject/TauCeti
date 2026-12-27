/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction.ResidueAction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.Algebra.Module.Torsion.ZMod
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Extension
import TauCeti.RingTheory.Invariant.GeometricPoint
import TauCeti.RingTheory.Polynomial.IsIntegral

/-!
# The mod `n` Galois image at a place of good reduction

Let `A` be a Dedekind domain with fraction field `F`, and let `π : A → k` be a surjective ring map
onto a field `k` with nonzero kernel, a place of `F` with residue field `k`. Let `W` be a
Weierstrass curve over `F` with an integral model `W_A` over `A` whose reduction `W_k = π(W_A)` is
elliptic, and let `n` be invertible in `k`. Let `L / F` be a finite Galois extension over which
`W` has all its `n ^ 2` points of order dividing `n`, and let `Ω` be an algebraic closure of `k`.

Reduction at a prime of the integral closure `B` of `A` in `L` above `ker π`, followed by an
embedding `ψ` of its residue field into `Ω`, is a bijection `W(L)[n] → W_k(Ω)[n]`: it is injective
since `n` is prime to the place, and both sides have `n ^ 2` points. It intertwines `g ∈ Gal(L/F)`
with `σ ∈ Gal(Ω/k)` whenever `f ∘ g = σ ∘ f` on `B`, where `f : B → Ω` is the composite of
reduction and `ψ` (`WeierstrassCurve.Affine.Point.map_cast_reductionHom_map_of_residue`). Every
`σ` is compatible with some `g`, and when the reduction of a monic polynomial over `A` splitting in
`L` has a Galois group over `k` at least as large as `Gal(L/F)`, every `g` is compatible with some
`σ` (`TauCeti.Algebra.IsInvariant.exists_algEquiv_comp_eq`). The images of the mod `n`
representations of `W` over `L` and of `W_k` over `Ω` are then conjugate.

## Main results

* `WeierstrassCurve.exists_linearEquiv_range_torsionGaloisRepresentation_eq`: under these
  hypotheses there is a `ZMod n`-linear isomorphism `e : W(L)[n] ≃ W_k(Ω)[n]` conjugating the image
  of `Gal(L/F)` on `W(L)[n]` onto the image of `Gal(Ω/k)` on `W_k(Ω)[n]`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.3.1.
* J.-P. Serre, *Topics in Galois Theory*, Jones and Bartlett 1992, §3.3.
-/

public section

open IsDedekindDomain IsLocalRing Polynomial

namespace WeierstrassCurve

variable {k A F L Ω : Type*} [Field k] [CommRing A] [Field F] [Algebra A F] [Field L]
  [Algebra F L] [DecidableEq L] [Field Ω] [Algebra k Ω] [DecidableEq Ω] {W : WeierstrassCurve F}
  [IsIntegral A W]

section Place

/-! ### Reduction at a height-one prime above the place

Here `π : A → k` is a ring map to a field over which `W_k = π(W_A)` is elliptic, `B ⊆ L` is a
Dedekind domain over `A` with fraction field `L`, and `u` is a height-one prime of `B`, with
valuation ring `O ⊆ L` and residue field `ℓ`, at which the residue of each `a ∈ A` is `π a`. The
map `ψ : ℓ → Ω` is a `k`-embedding. The algebra structures of `B` and `A` on `O` and of `k` on `ℓ`
are hypotheses, compatible with their maps to `L` and with `π`; there are no such instances in
general. -/

variable {π : A →+* k} [((integralModel A W).map π).IsElliptic] {B : Type*} [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Algebra B L] [IsFractionRing B L] [Algebra A L]
  [IsScalarTower A B L] [IsScalarTower A F L] {u : HeightOneSpectrum B}
  [Algebra B (u.valuation L).valuationSubring] [IsScalarTower B (u.valuation L).valuationSubring L]
  [Algebra A (u.valuation L).valuationSubring] [IsScalarTower A B (u.valuation L).valuationSubring]
  [Algebra k (ResidueField (u.valuation L).valuationSubring)]

omit [DecidableEq L] [DecidableEq Ω] in
/-- If the residues of `A` at `u` are given by `π`, then `W⁄L` is integral at `u` with elliptic
integral model, whose reduction is the base change of `W_k = π(W_A)` to the residue field. -/
private theorem exists_isElliptic_and_map_residue_eq
    (hres : ∀ a, residue (u.valuation L).valuationSubring (algebraMap A _ a) =
      algebraMap k (ResidueField (u.valuation L).valuationSubring) (π a)) :
    ∃ _ : IsIntegral (u.valuation L).valuationSubring (W⁄L),
      (integralModel (u.valuation L).valuationSubring (W⁄L)).IsElliptic ∧
      (integralModel _ (W⁄L)).map (residue (u.valuation L).valuationSubring) =
        ((integralModel A W).map π).baseChange (ResidueField (u.valuation L).valuationSubring) := by
  have hRS : (algebraMap (u.valuation L).valuationSubring L).comp
      (algebraMap A (u.valuation L).valuationSubring) = (algebraMap F L).comp (algebraMap A F) :=
    RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A B,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have := IsIntegral.baseChange hRS W
  have hmodel := integralModel_baseChange hRS W
  refine ⟨this, ⟨?_⟩, ?_⟩
  · rw [hmodel, map_Δ, ← notMem_maximalIdeal, ← residue_eq_zero_iff, hres]
    exact (_root_.map_ne_zero _).mpr (by simpa using (((integralModel A W).map π).isUnit_Δ).ne_zero)
  · rw [hmodel, map_map, baseChange, map_map]
    exact congrArg _ (RingHom.ext hres)

/-- **The `n`-torsion of `W` and of its reduction are equivariantly isomorphic.** If `W` has all
its `n ^ 2` points of order dividing `n` over `L`, with `n` invertible in `k`, there is a
`ZMod n`-linear isomorphism `e : W(L)[n] ≃ W_k(Ω)[n]` that conjugates the action of `g ∈ Gal(L/F)`
to that of `σ ∈ Gal(Ω/k)` whenever `ψ (res (g b)) = σ (ψ (res b))` for `b ∈ B`. The proof takes
for `e` reduction at `u` followed by `ψ`. -/
theorem exists_linearEquiv_conj_torsionGaloisRepresentation_eq [IsSepClosed Ω]
    (hres : ∀ a, residue (u.valuation L).valuationSubring (algebraMap A _ a) =
      algebraMap k (ResidueField (u.valuation L).valuationSubring) (π a))
    (ψ : ResidueField (u.valuation L).valuationSubring →ₐ[k] Ω) {n : ℕ} (hn : (n : k) ≠ 0)
    (hL : Nat.card (AddSubgroup.torsionBy (W⁄L).toAffine.Point n) = n ^ 2) :
    ∃ e : AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ) ≃ₗ[ZMod n]
      AddSubgroup.torsionBy (((integralModel A W).map π)⁄Ω).toAffine.Point (n : ℤ),
      ∀ (g : Gal(L/F)) (σ : Ω ≃ₐ[k] Ω), (∀ b : B, ∃ b' : B,
        g (algebraMap B L b) = algebraMap B L b' ∧
          ψ (residue _ (algebraMap B (u.valuation L).valuationSubring b')) =
            σ (ψ (residue _ (algebraMap B (u.valuation L).valuationSubring b)))) →
        e.conj (W.torsionGaloisRepresentation L n g) =
          ((integralModel A W).map π).torsionGaloisRepresentation Ω n σ := by
  classical
  obtain ⟨_, _, hC⟩ := exists_isElliptic_and_map_residue_eq (W := W) hres
  have hnu : (n : B) ∉ u.asIdeal := fun h ↦ hn <| by
    have := (u.natCast_residueField_valuationSubring_eq_zero_iff (K := L) n).mpr h
    rwa [← map_natCast (algebraMap k _), map_eq_zero_iff _ (algebraMap k _).injective] at this
  -- reduction followed by `ψ`, restricted to the `n`-torsion, is injective between sets of `n ^ 2`
  -- points
  let f := (Affine.Point.map ψ).comp ((AddEquiv.cast (M := fun V ↦ V.toAffine.Point)
    hC).toAddMonoidHom.comp (Affine.Point.reductionHom (u.valuation L) (W := (W⁄L).toAffine)))
  have hnΩ : ((n : ℤ) : Ω) ≠ 0 := by simpa using (_root_.map_ne_zero (algebraMap k Ω)).mpr hn
  have := (((integralModel A W).map π)⁄Ω).finite_torsionBy (n := n)
    (fun h ↦ hnΩ (by rw [h, Int.cast_zero]))
  have hbij : Function.Bijective (f.torsionByZModLinearMap n) := by
    refine Function.Injective.bijective_of_nat_card_le (fun P Q h ↦ Subtype.ext <|
      Affine.Point.injOn_reductionHom_torsionBy u hnu P.property Q.property <|
        (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC).injective
          (Affine.Point.map_injective ψ ?_)) ?_
    · exact (by simpa only [AddMonoidHom.coe_torsionByZModLinearMap_apply] using
        congrArg Subtype.val h : f P = f Q)
    rw [hL]
    -- the codomain is `(W_k⁄Ω).toAffine.Point`, written through `Affine.baseChange` by `map`
    convert (((integralModel A W).map π)⁄Ω).natCard_torsionBy hnΩ |>.le using 3
    · congr!
    · exact (Int.natAbs_natCast n).symm
  refine ⟨LinearEquiv.ofBijective (f.torsionByZModLinearMap n) hbij, fun g σ hgσ ↦ ?_⟩
  -- reduction carries `g` to `σ`
  have key (P : (W⁄L).toAffine.Point) :
      f (Affine.Point.map g.toAlgHom P) = Affine.Point.map σ.toAlgHom (f P) :=
    Affine.Point.map_cast_reductionHom_map_of_residue (u.valuation L) hC
      (u.exists_valuation_le_one_and_residue_eq ψ (σ := σ.toAlgHom) (τ := g.toAlgHom) hgσ) P
  refine LinearMap.ext fun P' ↦ ?_
  obtain ⟨P, rfl⟩ := (LinearEquiv.ofBijective (f.torsionByZModLinearMap n) hbij).surjective P'
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  simp only [LinearEquiv.ofBijective_apply, AddMonoidHom.coe_torsionByZModLinearMap_apply,
    coe_torsionGaloisRepresentation_apply]
  exact key P

end Place

section Rational

variable [IsDedekindDomain A] [IsFractionRing A F] [IsAlgClosure k Ω] {π : A →+* k}
  [((integralModel A W).map π).IsElliptic]

/-- **The mod `n` Galois image at a place of good reduction.** Let `π : A → k` be a surjective
ring map with nonzero kernel from a Dedekind domain `A` with fraction field `F` onto a field `k`,
let `W` be a curve over `F` with an integral model `W_A` over `A` whose reduction `W_k = π(W_A)` is
elliptic, and let `n` be invertible in `k`. Let `L / F` be a finite Galois extension over which
`W` has `n ^ 2` points of order dividing `n`, and suppose that some monic `q` over `A` splitting in
`L` has a reduction `q.map π` whose Galois group over `k` is at least as large as `Gal(L/F)`.
Then for an algebraic closure `Ω` of `k` there is a `ZMod n`-linear isomorphism
`W(L)[n] ≃ W_k(Ω)[n]` conjugating the image of `Gal(L/F)` onto the image of `Gal(Ω/k)`. -/
theorem exists_linearEquiv_range_torsionGaloisRepresentation_eq [FiniteDimensional F L]
    [IsGalois F L] (hπs : Function.Surjective π) (hπ : RingHom.ker π ≠ ⊥) {n : ℕ}
    (hn : (n : k) ≠ 0) (hL : Nat.card (AddSubgroup.torsionBy (W⁄L).toAffine.Point n) = n ^ 2)
    {q : A[X]} (hq : q.Monic) (hqs : ((q.map (algebraMap A F)).map (algebraMap F L)).Splits)
    (hcard : Nat.card Gal(L/F) ≤ Nat.card (q.map π).Gal) :
    ∃ e : AddSubgroup.torsionBy (W⁄L).toAffine.Point (n : ℤ) ≃ₗ[ZMod n]
      AddSubgroup.torsionBy (((integralModel A W).map π)⁄Ω).toAffine.Point (n : ℤ),
      Set.range (((integralModel A W).map π).torsionGaloisRepresentation Ω n) =
        e.conj '' Set.range (W.torsionGaloisRepresentation L n) := by
  classical
  let : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  have := integralClosure.isDedekindDomain A F L
  have := integralClosure.isFractionRing_of_finite_extension (A := A) F L
  have := TauCeti.Algebra.isInvariant_integralClosure A F L Gal(L/F)
  have : FaithfulSMul A (integralClosure A L) := .of_field_isFractionRing A _ F L
  -- a height-one prime `u` of the integral closure over `ker π`
  have := RingHom.ker_isPrime π
  obtain ⟨Q, -, hQ, hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := integralClosure A L) (RingHom.ker π) ⊥ (by rw [Ideal.under_bot]; exact bot_le)
  let u : HeightOneSpectrum (integralClosure A L) :=
    ⟨Q, hQ, fun h ↦ hπ (by rw [← hu, h, Ideal.under_bot])⟩
  -- its valuation ring, as an algebra over the integral closure and `A`
  let : Algebra (integralClosure A L) (u.valuation L).valuationSubring :=
    ((algebraMap _ L).codRestrict (u.valuation L).valuationSubring.toSubring
      fun b ↦ ((u.valuation L).mem_valuationSubring_iff _).mpr (u.valuation_le_one b)).toAlgebra
  have : IsScalarTower (integralClosure A L) (u.valuation L).valuationSubring L :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A (u.valuation L).valuationSubring :=
    ((algebraMap (integralClosure A L) _).comp (algebraMap A _)).toAlgebra
  have : IsScalarTower A (integralClosure A L) (u.valuation L).valuationSubring :=
    IsScalarTower.of_algebraMap_eq' rfl
  -- its residue field, as an algebra over `k` through `π`
  obtain ⟨φ, hres⟩ := u.exists_residue_algebraMap_eq (L := L) hπs hu.ge
  let : Algebra k (ResidueField (u.valuation L).valuationSubring) := φ.toAlgebra
  have := u.isAlgebraic_residueField_valuationSubring hres
  have := IsAlgClosure.isAlgClosed k (K := Ω)
  let ψ : ResidueField (u.valuation L).valuationSubring →ₐ[k] Ω := IsAlgClosed.lift
  obtain ⟨e, he⟩ := exists_linearEquiv_conj_torsionGaloisRepresentation_eq hres ψ hn hL
  -- the geometric point `B → ℓ → Ω` restricts to `π` on `A`
  let f : integralClosure A L →+* Ω := (ψ : _ →+* Ω).comp
    ((residue _).comp (algebraMap (integralClosure A L) (u.valuation L).valuationSubring))
  have hf : f.comp (algebraMap A _) = (algebraMap k Ω).comp π := RingHom.ext fun a ↦ by
    simp only [f, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hres]
    exact ψ.commutes (π a)
  have := IsAlgClosure.normal k Ω
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨g, hg⟩ := TauCeti.Algebra.IsInvariant.exists_comp_eq_algEquiv_comp A Gal(L/F) hf σ
    exact ⟨_, ⟨g, rfl⟩, he g σ (u.exists_residue_eq_of_comp_eq _ hg)⟩
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨σ, hσ⟩ := TauCeti.Algebra.IsInvariant.exists_algEquiv_comp_eq A Gal(L/F) hf
      (Splits.map_integralClosure hq
        (by rwa [IsScalarTower.algebraMap_eq A F L, ← Polynomial.map_map])) hcard g
    exact ⟨σ, (he g σ (u.exists_residue_eq_of_comp_eq _ hσ)).symm⟩

end Rational

end WeierstrassCurve
