/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.CharacterMultiplicity.Basic
public import TauCeti.RepresentationTheory.TorsionBy
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.Algebra.Group.PowerClassGroup.QuotSMulTop
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Module.ZMod.TensorProduct
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# The multiplicity of a character in the units of a number field modulo `p`

Let `L` be a number field, `G = Aut(L/K)` for a subfield `K`, and `k` a field of characteristic `p`,
where the prime `p` does not divide the order of `G`. This file computes the dimension of the
`χ`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ` for a nontrivial character `χ : G →* kˣ`. For `k = ZMod p` this
is an eigenspace of the group `(𝓞 L)ˣ/((𝓞 L)ˣ)^p` of units modulo `p`-th powers.

Two terms contribute. Modulo torsion the units form a lattice, whose multiplicities can be computed
in characteristic zero: lift `χ` to the Teichmüller character with values in the Witt vectors of an
algebraic closure of `k`, a domain of characteristic zero to which
`TauCeti.NumberField.Units.finrank_charEigenspace_units` applies. This gives the multiplicity of `χ`
in the permutation module `k[S_∞(L)]` of the infinite places, which for an odd character of
`Gal(L/F)` is `r₂(F)`. The torsion units, which vanish in characteristic zero, survive modulo `p`
when `L` contains a primitive `p`-th root of unity `ζ`. They are cyclic, so they contribute the line
spanned by the class of a generator, on which `G` acts through its action on `ζ`, that is, through
the cyclotomic character `IsPrimitiveRoot.autToPow`. The multiplicity of that one character is
therefore larger by one than its rank in characteristic zero.

## Main results

* `TauCeti.NumberField.Units.finrank_charEigenspace_units_of_isPrimitiveRoot`,
  `TauCeti.NumberField.Units.finrank_charEigenspace_units_of_not_exists_isPrimitiveRoot`: the
  multiplicity of a nontrivial character in the units modulo `p`, when `L` contains a primitive
  `p`-th root of unity and when it does not.
* For an odd character of `Gal(L/F)` the first term is `r₂(F)`:
  `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces_add` with a primitive
  `p`-th root of unity, and, in the same namespace,
  `finrank_charEigenspace_units_eq_nrComplexPlaces_of_not_exists_isPrimitiveRoot` without one.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Proposition 2.12.
-/

public section

open Module NumberField NumberField.InfinitePlace NumberField.Units Representation TensorProduct

namespace TauCeti.NumberField.Units

variable {K L k : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [Field k] {p : ℕ}
  [Algebra (ZMod p) k]

section Torsion

omit [NumberField L] in
/-- A unit, written additively, lies in the torsion subrepresentation of the units exactly when it
is a torsion unit. -/
private theorem mem_torsionSubrepresentation_units {u : Additive (𝓞 L)ˣ} :
    u ∈ (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).torsionSubrepresentation.toSubmodule ↔
      u.toMul ∈ torsion L := by
  rw [toSubmodule_torsionSubrepresentation, ← ofMul_toMul u, ofMul_mem_torsion_int_iff,
    toMul_ofMul, torsion]

/-- Without `p`-th roots of unity in `L`, the torsion units vanish modulo `p`. -/
private theorem subsingleton_tensorProduct_torsion_units (hp : p.Prime)
    (hroot : ¬ ∃ ζ : L, IsPrimitiveRoot ζ p) :
    Subsingleton (k ⊗[ℤ] (ofMulDistribMulAction (L ≃ₐ[K] L)
      (𝓞 L)ˣ).torsionSubrepresentation.toSubmodule) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul a t =>
    have htors := mem_torsionSubrepresentation_units.1 t.property
    obtain ⟨u, hu⟩ := (torsion_le_range_powMonoidHom_iff hp).2 hroot htors
    have hut : u ∈ torsion L := by
      rw [← hu, powMonoidHom_apply, torsion, CommGroup.mem_torsion, isOfFinOrder_pow] at htors
      exact (CommGroup.mem_torsion u).2 (htors.resolve_right hp.ne_zero)
    have ht : t = p • ⟨Additive.ofMul u, mem_torsionSubrepresentation_units.2 hut⟩ :=
      Subtype.ext <| by
        rw [AddSubmonoidClass.coe_nsmul, ← ofMul_pow, ← powMonoidHom_apply, hu, ofMul_toMul]
    have hpk : (p : k) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_self, map_zero]
    rw [ht, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul k, hpk, zero_smul]

omit [NumberField L] in
/-- An automorphism of `L` that raises a generator of the torsion units to the power `n` has
cyclotomic character `n` modulo `p`. -/
private theorem autToPow_eq_natCast_of_smul_eq_pow [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {μ : (𝓞 L)ˣ} (hμ : Subgroup.zpowers μ = torsion L)
    {g : L ≃ₐ[K] L} {n : ℕ} (hn : g • μ = μ ^ n) : (hζ.autToPow K g : ZMod p) = n := by
  rw [hζ.coe_autToPow_eq_natCast_iff]
  let z : (𝓞 L)ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit
  have hzζ : ((z : 𝓞 L) : L) = ζ := by rw [IsUnit.unit_spec, hζ.coe_toInteger]
  have hz : z ∈ torsion L := (CommGroup.mem_torsion z).2 <| isOfFinOrder_iff_pow_eq_one.2
    ⟨p, NeZero.pos p, (hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne p)).pow_eq_one⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hμ.ge hz)
  have hgz : g • z = z ^ n := by rw [← hj, smul_zpow', hn, ← zpow_natCast, zpow_comm, zpow_natCast]
  rw [← hzζ, ← algebraMap_smul_eq_apply, ← Units.coe_smul, hgz, Units.val_pow_eq_pow_val, map_pow]

/-- If `L` contains a primitive `p`-th root of unity `ζ`, then the torsion units modulo `p` form a
line on which `Aut(L/K)` acts through its action on `ζ`. -/
private theorem exists_span_eq_top_and_mem_charEigenspace_torsion_units [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) :
    ∃ v : k ⊗[ℤ] (ofMulDistribMulAction (L ≃ₐ[K] L)
        (𝓞 L)ˣ).torsionSubrepresentation.toSubmodule,
      v ≠ 0 ∧ Submodule.span k {v} = ⊤ ∧
        v ∈ ((ofMulDistribMulAction (L ≃ₐ[K] L)
          (𝓞 L)ˣ).torsionSubrepresentation.toRepresentation.baseChange k).charEigenspace
            ((Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow K)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨μ, hμ⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (torsion L)).1 inferInstance
  have hμt : μ ∈ torsion L := hμ.le (Subgroup.mem_zpowers μ)
  set T := (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).torsionSubrepresentation
  let t₀ : T.toSubmodule := ⟨Additive.ofMul μ, mem_torsionSubrepresentation_units.2 hμt⟩
  refine ⟨1 ⊗ₜ t₀, fun h0 ↦ ?_, eq_top_iff.2 fun x _ ↦ ?_, ?_⟩
  · -- otherwise `μ`, and with it every torsion unit, would be a `p`-th power
    refine (torsion_le_range_powMonoidHom_iff hp).1 (hμ ▸ Subgroup.zpowers_le.2
      ((quotSMulTop_mk_eq_zero_iff p μ).1 ?_)) ⟨ζ, hζ⟩
    by_contra hne
    refine one_tmul_ne_zero_of_nsmul_eq_zero (n := p) (k := k) (fun y ↦ ?_) hne ?_
    · rw [← natCast_zsmul]
      exact Module.mem_annihilator.1 (QuotSMulTop.mem_annihilator (Additive (𝓞 L)ˣ) (p : ℤ)) y
    · simpa using congrArg ((Submodule.mkQ _ ∘ₗ T.toSubmodule.subtype).lTensor k) h0
  · induction x with
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul a t =>
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
        (hμ.ge (mem_torsionSubrepresentation_units.1 t.property))
      have ht : t = n • t₀ := Subtype.ext <| by
        rw [Submodule.coe_smul, ← ofMul_zpow, hn, ofMul_toMul]
      rw [ht, Submodule.mem_span_singleton]
      exact ⟨n • a, by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]⟩
  · rw [mem_charEigenspace_iff]
    intro g
    obtain ⟨n, hn⟩ : ∃ n : ℕ, μ ^ n = g • μ := by
      have hgμ : g • μ ∈ Subgroup.zpowers μ :=
        hμ.ge <| (CommGroup.mem_torsion _).2 <|
          (MulDistribMulAction.toMonoidHom (𝓞 L)ˣ g).isOfFinOrder ((CommGroup.mem_torsion μ).1 hμt)
      exact ((CommGroup.mem_torsion μ).1 hμt).mem_powers_iff_mem_zpowers.2 hgμ
    have hg : T.toRepresentation g t₀ = n • t₀ := Subtype.ext <| by
      rw [Subrepresentation.coe_toRepresentation_apply, ofMulDistribMulAction_apply_apply,
        toMul_ofMul, ← hn, ofMul_pow, AddSubmonoidClass.coe_nsmul]
    rw [baseChange_apply, LinearMap.baseChange_tmul, hg, MonoidHom.comp_apply, Units.coe_map,
      MonoidHom.coe_ofClass, autToPow_eq_natCast_of_smul_eq_pow hζ hμ hn.symm, map_natCast,
      Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]

end Torsion

/-- The multiplicity in characteristic `p`, with the torsion units kept as an explicit term. -/
private theorem finrank_charEigenspace_units_eq_add_torsion (hp : p.Prime)
    (hG : ¬ p ∣ Nat.card (L ≃ₐ[K] L)) (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) +
        finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L)
          (𝓞 L)ˣ).torsionSubrepresentation.toRepresentation.baseChange k).charEigenspace χ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero fun h ↦ hG (h ▸ dvd_zero p)
  let E := AlgebraicClosure k
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  let _ : Algebra (WittVector p E) E := WittVector.constantCoeff.toAlgebra
  -- the Teichmüller lift `ψ` of `χ` to characteristic zero
  let ψ : (L ≃ₐ[K] L) →* (WittVector p E)ˣ :=
    (Units.map (WittVector.teichmuller p)).comp ((Units.map (algebraMap k E : k →* E)).comp χ)
  -- `algebraMap (WittVector p E) E` is the constant coefficient, by the choice of algebra above
  have hψ : (Units.map (algebraMap (WittVector p E) E : WittVector p E →* E)).comp ψ =
      (Units.map (algebraMap k E : k →* E)).comp χ :=
    MonoidHom.ext fun g ↦ Units.ext (WittVector.teichmuller_coeff_zero p _)
  have hψ1 : ψ ≠ 1 := by
    rintro h
    rw [h, MonoidHom.comp_one] at hψ
    refine hχ (MonoidHom.ext fun g ↦ Units.map_injective (algebraMap k E).injective ?_)
    simpa using (DFunLike.congr_fun hψ g).symm
  have hunit : IsUnit (Nat.card (L ≃ₐ[K] L) : WittVector p E) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ fun h ↦ hG ?_
    rwa [← CharP.cast_eq_zero_iff E p, ← map_natCast (WittVector.constantCoeff (p := p) (R := E)),
      WittVector.constantCoeff_apply]
  rw [← finrank_charEigenspace_baseChange_tower (B := E) _ χ,
    ← finrank_charEigenspace_baseChange_tower (B := E) (ofMulDistribMulAction (L ≃ₐ[K] L)
      (𝓞 L)ˣ).torsionSubrepresentation.toRepresentation χ,
    ← finrank_charEigenspace_baseChange (A := E) (ofMulAction k _ _), ← hψ,
    finrank_charEigenspace_baseChange_eq_add_torsion _ hunit, finrank_charEigenspace_units ψ hψ1,
    ← finrank_charEigenspace_baseChange_of_isUnit (A := E) hunit,
    ((baseChangeOfMulActionEquiv k E _ _).charEigenspaceEquiv _).finrank_eq,
    ((baseChangeOfMulActionEquiv (WittVector p E) E _ _).charEigenspaceEquiv _).finrank_eq]

/-- **The multiplicity of a character in the units modulo `p`, with `p`-th roots of unity.** Let `L`
be a number field containing a primitive `p`-th root of unity `ζ`, and let `k` be a field of
characteristic `p`, where the prime `p` does not divide the order of `Aut(L/K)`. The multiplicity of
a nontrivial character `χ : Aut(L/K) →* kˣ` in `k ⊗[ℤ] (𝓞 L)ˣ` is its multiplicity in the
permutation module `k[S_∞(L)]` of the infinite places, plus one if `χ` is the character by which
`Aut(L/K)` acts on `ζ`. The extra term is the class of the roots of unity. -/
theorem finrank_charEigenspace_units_of_isPrimitiveRoot [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (hG : ¬ p ∣ Nat.card (L ≃ₐ[K] L)) (χ : (L ≃ₐ[K] L) →* kˣ)
    (hχ : χ ≠ 1)
    [Decidable (χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow K))] :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) +
        if χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow K)
          then 1 else 0 := by
  obtain ⟨v, hv, hspan, hmem⟩ :=
    exists_span_eq_top_and_mem_charEigenspace_torsion_units (K := K) (k := k) hζ
  rw [finrank_charEigenspace_units_eq_add_torsion Fact.out hG χ hχ,
    finrank_charEigenspace_of_span_singleton_eq_top _ hv hspan hmem]

/-- **The multiplicity of a character in the units modulo `p`, without `p`-th roots of unity.** Let
`L` be a number field without a primitive `p`-th root of unity, and let `k` be a field of
characteristic `p`, where the prime `p` does not divide the order of `Aut(L/K)`. The multiplicity of
a nontrivial character `χ : Aut(L/K) →* kˣ` in `k ⊗[ℤ] (𝓞 L)ˣ` is its multiplicity in the
permutation module `k[S_∞(L)]` of the infinite places. -/
theorem finrank_charEigenspace_units_of_not_exists_isPrimitiveRoot (hp : p.Prime)
    (hroot : ¬ ∃ ζ : L, IsPrimitiveRoot ζ p) (hG : ¬ p ∣ Nat.card (L ≃ₐ[K] L))
    (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) := by
  have := subsingleton_tensorProduct_torsion_units (K := K) (k := k) hp hroot
  exact (finrank_charEigenspace_units_eq_add_torsion hp hG χ hχ).trans
    (add_eq_left.2 finrank_zero_of_subsingleton)

section Odd

variable {F : Type*} [Field F] [NumberField F] [Algebra F L] [IsGalois F L]

/-- **The multiplicity of an odd character in the units modulo `p`, with `p`-th roots of unity.**
Let `L/F` be a finite Galois extension of number fields whose degree is prime to `p`, with a
primitive `p`-th root of unity `ζ` in `L`, and let `k` be a field of characteristic `p`. Let `χ` be
a nontrivial character of `Gal(L/F)` with values in `k` that is not trivial on the stabilizer of any
infinite place above a real place of `F`. Then its multiplicity in `k ⊗[ℤ] (𝓞 L)ˣ` is `r₂(F) + 1`
if `χ` is the character by which `Gal(L/F)` acts on `ζ`, and `r₂(F)` otherwise. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces_add [Fact p.Prime]
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hG : ¬ p ∣ finrank F L) {χ : Gal(L/F) →* kˣ} (hχ : χ ≠ 1)
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ MulAction.stabilizer Gal(L/F) w ≤ χ.ker)
    [Decidable (χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow F))] :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      nrComplexPlaces F +
        if χ = (Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow F)
          then 1 else 0 := by
  rw [finrank_charEigenspace_units_of_isPrimitiveRoot hζ (by rwa [IsGalois.card_aut_eq_finrank]) χ
      hχ, finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces hodd]

/-- **The multiplicity of an odd character in the units modulo `p`, without `p`-th roots of unity.**
Let `L/F` be a finite Galois extension of number fields whose degree is prime to `p`, such that `L`
has no primitive `p`-th root of unity, and let `k` be a field of characteristic `p`. A nontrivial
character of `Gal(L/F)` with values in `k` that is not trivial on the stabilizer of any infinite
place above a real place of `F` has multiplicity `r₂(F)` in `k ⊗[ℤ] (𝓞 L)ˣ`. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces_of_not_exists_isPrimitiveRoot
    (hp : p.Prime) (hroot : ¬ ∃ ζ : L, IsPrimitiveRoot ζ p) (hG : ¬ p ∣ finrank F L)
    {χ : Gal(L/F) →* kˣ} (hχ : χ ≠ 1)
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ MulAction.stabilizer Gal(L/F) w ≤ χ.ker) :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      nrComplexPlaces F := by
  rw [finrank_charEigenspace_units_of_not_exists_isPrimitiveRoot hp hroot
      (by rwa [IsGalois.card_aut_eq_finrank]) χ hχ,
    finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces hodd]

end Odd

end TauCeti.NumberField.Units
