/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.BrauerNesbitt
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Charpoly.Frobenius
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Recognition by Brauer characters

Let `k` be a field of characteristic `p` containing a primitive `m`-th root of unity, `G` a finite
group in which the order of every `p`-regular element divides `m`, and
`τ : rootsOfUnity m k ≃* rootsOfUnity m L` an identification with the `m`-th roots of unity of a
field `L` of characteristic zero (for instance `L = ℂ`). Two finite-dimensional representations of
`G` over `k` have the same Brauer character exactly when they have the same composition factors
with multiplicity, that is, equivalent semisimplifications
(`Representation.nonempty_equiv_semisimplification_iff_brauerCharacter_eq`), and a semisimple
representation is determined up to equivalence by its Brauer character
(`Representation.nonempty_equiv_of_brauerCharacter_eq_of_isSemisimpleRepresentation`). The field
`k` need not be algebraically closed.

The proof reduces to the Brauer–Nesbitt theorem
(`Representation.nonempty_equiv_semisimplification_iff_charpoly_eq`) by showing that the Brauer
character determines the characteristic polynomial at every element
(`Representation.charpoly_eq_of_brauerCharacter_eq`).

* At a `p`-regular `g`, `ρ g` is diagonal in some basis with `m`-th roots of unity `dᵢ` on the
  diagonal, so the Brauer character at `g ^ j` is the power sum `∑ᵢ τ(dᵢ) ^ j`. In characteristic
  zero the power sums determine the multiset of the `τ(dᵢ)` (Newton's identities, through
  `Matrix.charpoly_eq_of_trace_pow_eq`), hence the multiset of the `dᵢ`, which are the roots of the
  characteristic polynomial of `ρ g`.
* An arbitrary `g` has a power `g ^ (p ^ a)` that is `p`-regular, and in characteristic `p` the
  characteristic polynomial of `(ρ g) ^ (p ^ a)` determines that of `ρ g`
  (`LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq`).

## Main results

* `Representation.charpoly_eq_of_forall_brauerCharacter_pow_eq`: at a `p`-regular `g`, the Brauer
  character on the powers of `g` determines the characteristic polynomial of `ρ g`.
* `Representation.charpoly_eq_of_brauerCharacter_eq`: the Brauer character determines the
  characteristic polynomial at every element.
* `Representation.nonempty_equiv_semisimplification_iff_brauerCharacter_eq`: **recognition of
  composition factors.** Equal Brauer characters if and only if equivalent semisimplifications.
* `Representation.nonempty_equiv_of_brauerCharacter_eq_of_isSemisimpleRepresentation`: a
  semisimple representation is determined by its Brauer character.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 10.2.2, p. 176.
-/

public section

open Module Polynomial

namespace TauCeti

variable {k L : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- The lift of a power of an `m`-th root of unity is the power of its lift. -/
theorem rootsOfUnityLift_pow {x : k} (hx : x ^ m = 1) (j : ℕ) :
    rootsOfUnityLift τ (x ^ j) = rootsOfUnityLift τ x ^ j := by
  induction j with
  | zero => simp [rootsOfUnityLift_one]
  | succ j ih =>
    have hxj : (x ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    rw [pow_succ, rootsOfUnityLift_mul τ hxj hx, ih, pow_succ]

end TauCeti

namespace Representation

open TauCeti

variable {k L G V W : Type*} [Field k] [Field L] [CharZero L] {m : ℕ} [NeZero m] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L) {ρ : Representation k G V}
  {σ : Representation k G W}

omit [CharZero L] in
/-- If `ρ g` is diagonal in the basis `b` with `m`-th roots of unity `d i` on the diagonal, the
Brauer character at a `p`-regular power `g ^ j` is the power sum `∑ i, τ(d i) ^ j`. -/
private theorem brauerCharacter_pow_eq_sum {g : G} (hg : p.Coprime (orderOf g)) {ι : Type*}
    [Fintype ι] (b : Basis ι k V) {d : ι → k} (hb : ∀ i, ρ g (b i) = d i • b i)
    (hd : ∀ i, d i ^ m = 1) (j : ℕ) :
    ρ.brauerCharacter p τ (g ^ j) = ∑ i, rootsOfUnityLift τ (d i) ^ j := by
  have hbj (i : ι) : ρ (g ^ j) (b i) = d i ^ j • b i := by
    rw [map_pow]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_apply_eq_comp, hb, map_smul, ih, smul_smul, pow_succ']
  rw [brauerCharacter_eq_sum_of_apply_eq_smul p τ ρ
    (hg.coprime_dvd_right (orderOf_pow_dvd j)) b hbj]
  exact Finset.sum_congr rfl fun i _ ↦ rootsOfUnityLift_pow τ (hd i) j

/-- **The Brauer character on the powers of a `p`-regular element determines its characteristic
polynomial.** If `k` contains a primitive `m`-th root of unity, the order of `g` is prime to `p`
and divides `m`, and `ρ` and `σ` have the same Brauer character at every power of `g`, then `ρ g`
and `σ g` have the same characteristic polynomial. -/
theorem charpoly_eq_of_forall_brauerCharacter_pow_eq [HasEnoughRootsOfUnity k m] {g : G}
    (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m)
    (h : ∀ j, ρ.brauerCharacter p τ (g ^ j) = σ.brauerCharacter p τ (g ^ j)) :
    (ρ g).charpoly = (σ g).charpoly := by
  classical
  obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul (ρ := ρ) hgm
  obtain ⟨b', d', hb', hd'⟩ := exists_basis_apply_eq_smul (ρ := σ) hgm
  have hpow (j : ℕ) : ∑ i, rootsOfUnityLift τ (d i) ^ j = ∑ i, rootsOfUnityLift τ (d' i) ^ j := by
    rw [← brauerCharacter_pow_eq_sum p τ hg b hb hd, ← brauerCharacter_pow_eq_sum p τ hg b' hb' hd',
      h]
  -- The dimensions agree: the power sums at `j = 0` are the dimensions.
  have hdim : finrank k V = finrank k W := by
    simpa using hpow 0
  -- The diagonal matrices of the lifted eigenvalues have the same characteristic polynomial.
  have hchar : (Matrix.diagonal fun i ↦ rootsOfUnityLift τ (d i)).charpoly =
      (Matrix.diagonal fun i ↦ rootsOfUnityLift τ (d' i)).charpoly :=
    Matrix.charpoly_eq_of_trace_pow_eq (by simp [hdim]) fun j _ _ ↦ by
      simp [Matrix.diagonal_pow, Matrix.trace_diagonal, hpow j]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hchar
  have hroots := congrArg Polynomial.roots hchar
  rw [roots_prod_X_sub_C_map, roots_prod_X_sub_C_map] at hroots
  -- The lift is injective on the `m`-th roots of unity, so the eigenvalues agree.
  let μ (i : Fin (finrank k V)) : rootsOfUnity m k := rootsOfUnity.mkOfPowEq (d i) (hd i)
  let μ' (i : Fin (finrank k W)) : rootsOfUnity m k := rootsOfUnity.mkOfPowEq (d' i) (hd' i)
  let ψ : rootsOfUnity m k → L := fun ζ ↦ ((τ ζ : Lˣ) : L)
  have hψ : Function.Injective ψ := fun ζ ζ' hζ ↦
    τ.injective (Subtype.ext (Units.ext hζ))
  have hlift (x : rootsOfUnity m k) : rootsOfUnityLift τ ((x : kˣ) : k) = ψ x :=
    rootsOfUnityLift_coe τ x
  have hcoe : (fun i ↦ ((μ i : kˣ) : k)) = d := funext fun i ↦ rootsOfUnity.coe_mkOfPowEq (hd i)
  have hcoe' : (fun i ↦ ((μ' i : kˣ) : k)) = d' :=
    funext fun i ↦ rootsOfUnity.coe_mkOfPowEq (hd' i)
  have hμ : Finset.univ.val.map μ = Finset.univ.val.map μ' := by
    refine Multiset.map_injective hψ ?_
    rw [Multiset.map_map, Multiset.map_map]
    convert hroots using 2
    · rw [Function.comp_apply, ← hlift, ← congrFun hcoe]
    · rw [Function.comp_apply, ← hlift, ← congrFun hcoe']
  have hd_eq : Finset.univ.val.map d = Finset.univ.val.map d' := by
    have := congrArg (Multiset.map fun ζ : rootsOfUnity m k ↦ ((ζ : kˣ) : k)) hμ
    rwa [Multiset.map_map, Multiset.map_map, Function.comp_def, Function.comp_def, hcoe,
      hcoe'] at this
  rw [LinearMap.charpoly_eq_prod_of_apply_eq_smul b hb,
    LinearMap.charpoly_eq_prod_of_apply_eq_smul b' hb', Finset.prod_eq_multiset_prod,
    Finset.prod_eq_multiset_prod]
  have := congrArg (fun s ↦ (s.map fun x ↦ X - C x).prod) hd_eq
  rwa [Multiset.map_map, Multiset.map_map] at this

/-- **The Brauer character determines the characteristic polynomials.** Let `k` be a field of
characteristic `p` containing a primitive `m`-th root of unity, and `G` a finite group in which
the order of every `p`-regular element divides `m`. Two finite-dimensional representations with
the same Brauer character have the same characteristic polynomial at every element of `G`. -/
theorem charpoly_eq_of_brauerCharacter_eq [Finite G] [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (h : ρ.brauerCharacter p τ = σ.brauerCharacter p τ) (g : G) :
    (ρ g).charpoly = (σ g).charpoly := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, n, hpn, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos_iff.2 (isOfFinOrder_of_finite g)).ne' p hp.one_lt.ne'
  -- `s = g ^ (p ^ a)` is `p`-regular, of order `n`.
  have hs : orderOf (g ^ p ^ a) = n := by
    rw [orderOf_pow' g (pow_ne_zero _ hp.ne_zero), hn, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hcop : p.Coprime (orderOf (g ^ p ^ a)) := hs ▸ (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  refine LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq p (k := a) ?_
  rw [← map_pow, ← map_pow]
  exact charpoly_eq_of_forall_brauerCharacter_pow_eq p τ hcop (hdvd _ hcop)
    fun j ↦ congrFun h _

/-- **Recognition of composition factors by Brauer characters.** Let `k` be a field of
characteristic `p` containing a primitive `m`-th root of unity, and `G` a finite group in which
the order of every `p`-regular element divides `m`. Two finite-dimensional representations of `G`
over `k` have the same Brauer character if and only if they have the same composition factors with
multiplicity, that is, equivalent semisimplifications. -/
theorem nonempty_equiv_semisimplification_iff_brauerCharacter_eq [Finite G] [Fact p.Prime]
    [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) :
    Nonempty (ρ.semisimplification.Equiv σ.semisimplification) ↔
      ρ.brauerCharacter p τ = σ.brauerCharacter p τ := by
  rw [nonempty_equiv_semisimplification_iff_charpoly_eq]
  refine ⟨fun h ↦ funext fun g ↦ ?_, charpoly_eq_of_brauerCharacter_eq p τ hdvd⟩
  by_cases hg : p.Coprime (orderOf g)
  · rw [brauerCharacter_of_coprime p τ _ hg, brauerCharacter_of_coprime p τ _ hg, h g]
  · rw [brauerCharacter_of_not_coprime p τ _ hg, brauerCharacter_of_not_coprime p τ _ hg]

/-- **A semisimple representation is determined by its Brauer character.** Let `k` be a field of
characteristic `p` containing a primitive `m`-th root of unity, and `G` a finite group in which
the order of every `p`-regular element divides `m`. Two finite-dimensional semisimple
representations of `G` over `k` with the same Brauer character are equivalent. -/
theorem nonempty_equiv_of_brauerCharacter_eq_of_isSemisimpleRepresentation [Finite G]
    [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) [ρ.IsSemisimpleRepresentation]
    [σ.IsSemisimpleRepresentation] (h : ρ.brauerCharacter p τ = σ.brauerCharacter p τ) :
    Nonempty (ρ.Equiv σ) :=
  nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation ρ σ
    (charpoly_eq_of_brauerCharacter_eq p τ hdvd h)

end Representation
