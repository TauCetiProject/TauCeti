/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.AffineSpace.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
import TauCeti.AlgebraicGeometry.AffineSpace.BaseChange
import TauCeti.AlgebraicGeometry.Chow.AffineSpace
import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
import TauCeti.AlgebraicGeometry.Chow.PullbackSurjective

/-!
# Pullback of cycles to the affine line, and the Chow groups of affine space

For a quasi-compact scheme `X` locally of finite type over a field, every class in
`CH_{m+1}(𝔸¹_X)` is the class of the pullback of an `m`-cycle on `X`
(`Chow.cycleClass_comp_cyclesPullback_affineLine_surjective`). This is the case of the trivial line
bundle in Fulton, *Intersection Theory*, Proposition 1.9. The fibres of `𝔸¹_X ⟶ X` are affine lines
over the residue fields, on which every closed point is the divisor of a polynomial, so that `CH_0`
vanishes.

Applied to `X = 𝔸ⁿ_K` over a field `K`, with `𝔸ⁿ⁺¹_K = 𝔸¹_{𝔸ⁿ_K}`, this shows by induction on `n`
that the Chow groups `CH_j(𝔸ⁿ_K)` vanish for `j < n`
(`Chow.subsingleton_chowGroup_affineSpace_of_lt`): `CH_j(𝔸ⁿ⁺¹_K)` is the image of
`CH_{j-1}(𝔸ⁿ_K)` under flat pullback, and `CH_{-1}` vanishes. This is the case of affine
spaces over a field of Fulton, *Intersection Theory*, Proposition 1.9.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Chow

/-- **Pullback to the affine line is surjective.** For a quasi-compact scheme `X` locally of finite
type over a field, every class in `CH_{m+1}(𝔸¹_X)` is the class of the pullback of an `m`-cycle
on `X`. -/
theorem cycleClass_comp_cyclesPullback_affineLine_surjective (k : Type u) [Field k] (σ : Type u)
    [Unique σ] (X : Scheme.{u}) [CompactSpace X] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [𝔸(σ; X).Over (Spec (.of k))]
    [LocallyOfFiniteType (𝔸(σ; X) ↘ Spec (.of k))] [(𝔸(σ; X) ↘ X).IsOver (Spec (.of k))]
    [IsLocallyNoetherian 𝔸(σ; X)] {m : ℤ} :
    Function.Surjective ((cycleClass (X := 𝔸(σ; X))).comp
      (cyclesPullback k (𝔸(σ; X) ↘ X) 1 (m := m))) := by
  have : CompactSpace 𝔸(σ; X) := QuasiCompact.compactSpace_of_compactSpace (𝔸(σ; X) ↘ X)
  refine cycleClass_comp_cyclesPullback_surjective k _ 1 fun x j hj ↦ ?_
  obtain rfl : j = 0 := by omega
  let K := X.residueField x
  let e : Spec (.of (MvPolynomial σ K)) ≅ Spec (.of (Polynomial K)) :=
    Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K σ).symm.toRingEquiv.toCommRingCatIso.op
  have := subsingleton_chowGroup_zero_affineLine K
  exact (ChowGroup.equivOfIso (AffineSpace.fiberIso σ X x ≪≫ e)).toEquiv.subsingleton

/-- The case of `subsingleton_chowGroup_affineSpace_of_lt` for the variables `Fin n`, by
induction on `n`. -/
private theorem subsingleton_chowGroup_affineSpace_fin_of_lt (K : Type u) [Field K] (n : ℕ)
    {j : ℤ} (hj : j < n) : Subsingleton (ChowGroup (Spec (.of (MvPolynomial (Fin n) K))) j) := by
  induction n generalizing j with
  | zero => exact ChowGroup.subsingleton_of_neg _ (by simpa using hj)
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, j = m + 1 := ⟨j - 1, by ring⟩
    -- `𝔸ⁿ⁺¹_K` is the affine line over `X = 𝔸ⁿ_K`, with its structure of scheme over `K`.
    let X := Spec (.of (MvPolynomial (Fin n) K))
    let σ := PUnit.{u + 1}
    let _ : X.Over (Spec (.of K)) := ⟨Spec.algebraMap K (MvPolynomial (Fin n) K)⟩
    have : LocallyOfFiniteType (X ↘ Spec (.of K)) := LocallyOfFiniteType.Spec_algebraMap
    let _ : 𝔸(σ; X).Over (Spec (.of K)) := ⟨𝔸(σ; X) ↘ X ≫ X ↘ Spec (.of K)⟩
    have : (𝔸(σ; X) ↘ X).IsOver (Spec (.of K)) := ⟨rfl⟩
    have : LocallyOfFiniteType (𝔸(σ; X) ↘ Spec (.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (𝔸(σ; X) ↘ X ≫ X ↘ Spec (.of K)))
    have : IsLocallyNoetherian 𝔸(σ; X) :=
      LocallyOfFiniteType.isLocallyNoetherian (𝔸(σ; X) ↘ Spec (.of K))
    have := ih (j := m) (by push_cast at hj; omega)
    -- Every class on the affine line over `X` is a pullback of a class in `CH_m(X) = 0`.
    have hsurj := cycleClass_comp_cyclesPullback_affineLine_surjective K σ X (m := m)
    have : Subsingleton (ChowGroup 𝔸(σ; X) (m + 1)) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨α, rfl⟩ := hsurj a
      obtain ⟨β, rfl⟩ := hsurj b
      simp only [AddMonoidHom.coe_comp, Function.comp_apply,
        ← ChowGroup.flatPullback_cycleClass]
      exact congrArg _ (Subsingleton.elim _ _)
    let e : MvPolynomial (Fin (n + 1)) K ≃+* MvPolynomial σ (MvPolynomial (Fin n) K) :=
      (MvPolynomial.finSuccEquiv K n).toRingEquiv.trans
        (MvPolynomial.uniqueAlgEquiv (MvPolynomial (Fin n) K) σ).symm.toRingEquiv
    let i : 𝔸(σ; X) ≅ Spec (.of (MvPolynomial (Fin (n + 1)) K)) :=
      AffineSpace.SpecIso σ (.of (MvPolynomial (Fin n) K)) ≪≫
        Scheme.Spec.mapIso e.toCommRingCatIso.op
    exact (ChowGroup.equivOfIso i.symm (k := m + 1)).toEquiv.subsingleton

/-- **The Chow groups of affine space vanish below its dimension.** For a field `K` and a finite
type `σ`, the Chow groups `CH_j(𝔸^σ_K)` of the affine space `Spec K[σ]` vanish for
`j < Nat.card σ`. -/
theorem subsingleton_chowGroup_affineSpace_of_lt (K : Type u) [Field K] {σ : Type u} [Finite σ]
    {j : ℤ} (hj : j < Nat.card σ) :
    Subsingleton (ChowGroup (Spec (.of (MvPolynomial σ K))) j) := by
  have := subsingleton_chowGroup_affineSpace_fin_of_lt K (Nat.card σ) hj
  let e := (MvPolynomial.renameEquiv K (Finite.equivFin σ)).toRingEquiv
  let i : Spec (.of (MvPolynomial σ K)) ≅ Spec (.of (MvPolynomial (Fin (Nat.card σ)) K)) :=
    Scheme.Spec.mapIso e.symm.toCommRingCatIso.op
  exact (ChowGroup.equivOfIso i (k := j)).toEquiv.subsingleton

end TauCeti.AlgebraicGeometry.Chow
