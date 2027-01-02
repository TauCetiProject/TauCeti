/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.RootsOfUnity
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Center
import TauCeti.LinearAlgebra.FreeModule.ModN
import TauCeti.LinearAlgebra.PerfectPairing.ModN

/-!
# Central cocharacters and their restrictions to the roots of unity

Let `G` be an affine group with a split maximal torus `T`, and let `P` be a root datum that is
identified with the root datum of `(G, T)` by a root model. An element `y` of the coweight lattice
of `P` gives a cocharacter `𝔾ₘ → T → G`. This file determines when this cocharacter, or its
restriction to the group `μ_n` of `n`th roots of unity, is central in `G`, and when two elements of
the lattice have the same restriction to `μ_n`.

* The cocharacter of `y` is central exactly when `⟨α, y⟩ = 0` for all roots `α`.
* Its restriction to `μ_n` is central exactly when `n` divides `⟨α, y⟩` for all roots `α`.
* The cocharacters of `y` and `y'` have the same restriction to `μ_n` exactly when
  `y - y' ∈ n Y`. So the homomorphisms `μ_n → T` that extend to `𝔾ₘ` form the group `Y / n Y`.

The method is to evaluate at the universal points of `𝔾ₘ` and `μ_n`, which are the unit `T` of
`k[T, T⁻¹]` and the generator of the group algebra `k[ℤ/n]`. The first has infinite order and the
second has order `n`. The results on the centre are proved over a field, for a connected group,
where the central points of the torus are known.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_cocharacter_iff` and
  `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_restrictToRootsOfUnityGroup_cocharacter_iff`:
  the criteria for a cocharacter and its restriction to `μ_n` to be central.
* `TauCeti.SplitMaximalTorus.RootModel.restrictToRootsOfUnityGroup_cocharacter_eq_iff`: the
  criterion for two cocharacters to have the same restriction to `μ_n`. The case where one of them
  is trivial is
  `restrictToRootsOfUnityGroup_cocharacter_eq_unitBialgHom_comp_counitBialgHom_iff`.
-/

public section

noncomputable section

open WithConv TauCeti.RootsOfUnityGroup

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section CommRing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [CommRing k]
  [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)

/-- Two cocharacters of the maximal torus have the same restriction to `μ_n` exactly when they are
congruent modulo `n`. -/
theorem restrictToRootsOfUnityGroup_cocharacter_eq_iff {n : ℕ} {y y' : Y} :
    (M.cocharacter y).restrictToRootsOfUnityGroup n =
        (M.cocharacter y').restrictToRootsOfUnityGroup n ↔
      ∃ z, y - y' = n • z := by
  have : Nontrivial k := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have h : (M.cocharacter y).restrictToRootsOfUnityGroup n =
        (M.cocharacter y').restrictToRootsOfUnityGroup n ↔
      ∀ x, (n : ℤ) ∣ P.toLinearMap x (y - y') := by
    -- Compare the values at the generator of `k[ℤ/n]`, which has order `n`. The sides are exchanged
    -- because `Int.modEq_iff_dvd` turns `a ≡ b` into a statement on `b - a`.
    rw [eq_comm]
    simp [BialgHom.restrictToRootsOfUnityGroup_eq_iff, cocharacterPoints_apply,
      M.torusPoints_injective.eq_iff, MonoidHom.ext_iff, zpow_eq_zpow_iff_modEq, Int.modEq_iff_dvd]
  rw [h]
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ x ↦ ⟨P.toLinearMap x z, by simp [hz]⟩⟩
  -- The reduction modulo `n` of the perfect pairing of the root datum is injective on `Y / n Y`.
  have h₀ : ModN.pairing n P.toLinearMap.flip (ModN.mkQ n (y - y')) = 0 :=
    AddMonoidHom.ext fun x ↦ by
      rw [ModN.pairing_mkQ_apply, LinearMap.flip_apply, zero_apply,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h x
  obtain ⟨z, hz⟩ := ModN.mkQ_eq_zero_iff.mp <| (map_eq_zero_iff _ <|
    ModN.injective_pairing (LinearMap.IsPerfPair.bijective_right P.toLinearMap)).mp h₀
  exact ⟨z, hz.symm⟩

/-- The restriction to `μ_n` of the cocharacter of `y` is trivial exactly when `y` is divisible by
`n`. -/
theorem restrictToRootsOfUnityGroup_cocharacter_eq_unitBialgHom_comp_counitBialgHom_iff {n : ℕ}
    {y : Y} : (M.cocharacter y).restrictToRootsOfUnityGroup n =
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H) ↔ ∃ z, y = n • z := by
  have h : (M.cocharacter 0).restrictToRootsOfUnityGroup n =
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H) := by
    refine BialgHom.coe_toAlgHom_injective <| toConv_injective ?_
    rw [BialgHom.toConv_restrictToRootsOfUnityGroup, pointsHom_cocharacter, cocharacterPoints_apply,
      RootPairing.cocharacterHom_zero]
    ext h
    simp [one_apply]
  rw [← h, restrictToRootsOfUnityGroup_cocharacter_eq_iff, sub_zero]

end CommRing

section Field

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)

/-- The value at `u` of the cocharacter of `y` is central exactly when `u ^ ⟨α, y⟩ = 1` for every
root `α`. -/
theorem isCentralPoint_cocharacterPoints_iff {A : Type*} [CommRing A] [Algebra k A] {y : Y}
    {u : Aˣ} : HopfAlgebra.IsCentralPoint (M.cocharacterPoints y u) ↔
      ∀ i, u ^ P.root' i y = 1 := by
  simp [cocharacterPoints_apply, isCentralPoint_torusPoints_iff]

/-- **A cocharacter of the maximal torus is central exactly when it pairs to `0` with every
root.** -/
theorem isCentralPoint_cocharacter_iff {y : Y} :
    HopfAlgebra.IsCentralPoint (toConv (M.cocharacter y).toAlgHom) ↔ ∀ i, P.root' i y = 0 := by
  rw [toConv_cocharacter, isCentralPoint_cocharacterPoints_iff]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  have h := congrArg Units.val h
  rw [LaurentPolynomial.genericUnit_zpow_val, Units.val_one, ← LaurentPolynomial.T_zero,
    LaurentPolynomial.T, LaurentPolynomial.T] at h
  exact (AddMonoidAlgebra.single_left_inj one_ne_zero).mp h

/-- **The restriction of a cocharacter of the maximal torus to `μ_n` is central exactly when its
pairings with the roots are divisible by `n`.** -/
theorem isCentralPoint_restrictToRootsOfUnityGroup_cocharacter_iff {n : ℕ} {y : Y} :
    HopfAlgebra.IsCentralPoint (toConv ((M.cocharacter y).restrictToRootsOfUnityGroup n).toAlgHom) ↔
      ∀ i, (n : ℤ) ∣ P.root' i y := by
  rw [BialgHom.toConv_restrictToRootsOfUnityGroup, pointsHom_cocharacter,
    isCentralPoint_cocharacterPoints_iff]
  simp only [← orderOf_dvd_iff_zpow_eq_one, orderOf_toHomUnits_generator]

end Field

end TauCeti.SplitMaximalTorus.RootModel
