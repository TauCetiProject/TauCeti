/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence

/-!
# Conjugacy of cocharacters and maximal tori

Let `G = Spec H` be an affine group of finite type over an algebraically closed field, and let
`T = D(X)` be a maximal torus of `G`, given by a surjective bialgebra morphism `π : H → k[X]`, with
Weyl group `W = BialgHom.weylGroup π hπ` acting on `X`. The conjugacy classes of cocharacters of `G`
are the Weyl orbits of cocharacters of `T`: every cocharacter of `G` is conjugate to one of `T`, and
two cocharacters of `T` are conjugate in `G` exactly when they are conjugate under `W`. The group
need not be connected, reduced or reductive.

For the second statement, let `g` conjugate `ψ'` to `ψ`, and let `Z` be the centralizer of `ψ'`.
Since `T` lies in `Z` and in `g Z g⁻¹`, some point `n` of the normalizer of `T` satisfies
`n Z = g Z`, and it conjugates `ψ'` to `ψ`. This uses the conjugacy of the maximal tori of `Z`.

## Main results

* `BialgHom.exists_conjCocharacter_cocharacter_eq`: every cocharacter is conjugate into a given
  maximal torus.
* `BialgHom.exists_conjCocharacter_cocharacter_eq_iff`: the Weyl group controls the conjugacy of the
  cocharacters of a maximal torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), §17.b, for the conjugacy of maximal tori.
* R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
  Lemma 1.1.3, for the conjugacy classes of cocharacters as Weyl orbits.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v

variable {k : Type u} {X : Type v} [Field k] [IsAlgClosed k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}

/-- **Every cocharacter is conjugate to a cocharacter of a given maximal torus** `T`: for a
cocharacter `l` of `G`, there are a rational point `g` of `G` and a cocharacter `ψ` of `T` such that
`g` conjugates `ψ` to `l`. The group need not be connected or reduced. -/
theorem exists_conjCocharacter_cocharacter_eq
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (g : WithConv (H →ₐ[k] k)) (ψ : X →* Multiplicative ℤ),
      (π.cocharacter ψ).conjCocharacter g = l := by
  -- The image of `l` is a torus, which lies in a maximal torus, and the maximal tori are conjugate.
  obtain ⟨J, hJ, hJT⟩ := HopfIdeal.exists_isMaximalTorus_le H
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (H := H) (CommHopfAlgCat.ofHom l))
  obtain ⟨g, rfl⟩ := hT.exists_conjugate_eq hJT
  obtain ⟨ψ, hψ⟩ := (exists_cocharacter_eq_iff hπ (l := l.conjCocharacter g⁻¹)).mpr fun x hx ↦ by
    have hx' : x ∈ (HopfIdeal.ker l).conjugate g⁻¹ :=
      (HopfIdeal.conjugate_le_iff_le_conjugate_inv _ _ g).mp hJ
        ((HopfIdeal.mem_kerOfSurjective π hπ).mpr hx)
    rw [conjCocharacter_apply]
    exact (HopfIdeal.mem_ker _).mp (HopfIdeal.mem_conjugate.mp hx')
  exact ⟨g, ψ, by rw [hψ, conjCocharacter_conjCocharacter, mul_inv_cancel, conjCocharacter_one]⟩

/-- **Fusion of cocharacters is controlled by the Weyl group**: two cocharacters of a maximal torus
are conjugate in `G` exactly when they are conjugate under the Weyl group. The group need not be
connected or reduced. -/
theorem exists_conjCocharacter_cocharacter_eq_iff
    (hT : HopfIdeal.IsMaximalTorus k H.obj (HopfIdeal.kerOfSurjective π hπ))
    {ψ ψ' : X →* Multiplicative ℤ} :
    (∃ g, (π.cocharacter ψ').conjCocharacter g = π.cocharacter ψ) ↔
      ∃ w ∈ weylGroup π hπ, ψ'.comp w.toMonoidHom = ψ := by
  simp only [mem_weylGroup_iff_exists_normalizerCharacterHom_eq]
  constructor
  · rintro ⟨g, hg⟩
    -- Let `Z` be the centralizer of `ψ'`. Then `T` lies in `Z` and in `g Z g⁻¹`, so a point `n` of
    -- the normalizer of `T` maps the coset of `1` modulo `Z` to that of `g`.
    have hle (ψ : X →* Multiplicative ℤ) :
        leviDefiningHopfIdeal (π.cocharacter ψ) ≤ HopfIdeal.kerOfSurjective π hπ := fun _ hx ↦
      (HopfIdeal.mem_kerOfSurjective π hπ).mpr <| BialgHom.mem_ker_toAlgHom_toRingHom.mp <|
        π.leviDefiningHopfIdeal_cocharacter_le_ker ψ (HopfIdeal.mem_toIdeal.mpr hx)
    obtain ⟨n, hn, h⟩ := hT.exists_mem_stabilizer_smul_mk_eq
      (B := leviDefiningHopfIdeal (π.cocharacter ψ')) (g₁ := 1) (g₂ := g)
      (by rw [HopfIdeal.conjugate_one]; exact hle ψ')
      (by rw [← leviDefiningHopfIdeal_conjCocharacter, hg]; exact hle ψ)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq,
      quotientPointsSubgroup_leviDefiningHopfIdeal, ← conjCocharacter_eq_self_iff] at h
    rw [MulAction.mem_stabilizer_iff, HopfIdeal.smul_eq_conjugate, ← mem_normalizerPoints] at hn
    refine ⟨_, ⟨(⟨n, hn⟩ : normalizerPoints π hπ)⁻¹, rfl⟩, cocharacter_injective hπ ?_⟩
    rw [← conjCocharacter_cocharacter, ← hg]
    conv_rhs => rw [← h, conjCocharacter_conjCocharacter, mul_inv_cancel_left]
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨_, (conjCocharacter_cocharacter π hπ n⁻¹ ψ').trans (by rw [inv_inv])⟩

end BialgHom
