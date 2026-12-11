/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.CocycleField
public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range

/-!
# The first layer of a prime-power cyclotomic tower

Suppose `K` contains the `p ^ d`-th roots of unity but lacks a primitive `p ^ (d + 1)`-th
root. For odd `p` and positive `d`, or for `p = 2` and `d ≥ 2`, the cyclotomic image is
`1 + p ^ d ℤ_p`. The next layer has degree `p`, and it contains every subextension of
`K(μ_{p^∞}) / K` whose Galois group is killed by `p`. In particular, a cocycle field with
coefficients killed by `p` meets this tower either in `K` or in `K(μ_{p^(d+1)})`.

## References

* N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod p Galois
  representations over global fields*, Invent. Math. 228 (2022), 415–492, §3.
-/

public section

open IntermediateField

namespace TauCeti

variable {p d : ℕ} [Fact p.Prime] {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [∀ n : ℕ, HasEnoughRootsOfUnity Ω (p ^ n)]

/-- An automorphism fixes `K(μ_{p^n})` exactly when its cyclotomic character is `1` modulo
`p ^ n`. -/
theorem fixingSubgroup_adjoin_pow_eq_one (n : ℕ) :
    (adjoin K {x : Ω | x ^ p ^ n = 1}).fixingSubgroup =
      (unitsPrincipal p n).comap
        ((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut Gal(Ω/K) Ω)) := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_comap,
    mem_unitsPrincipal_iff_toZModPow]
  simp only [← AlgEquiv.smul_def]
  rw [forall_mem_adjoin_smul_eq_self_iff]
  simp only [Set.mem_ofPred_eq, AlgEquiv.smul_def]
  let c := (cyclotomicCharacter Ω p σ.toRingEquiv).val.toZModPow n
  have hspec (x : Ω) (hx : x ^ p ^ n = 1) : σ x = x ^ c.val :=
    cyclotomicCharacter.spec p σ.toRingEquiv x hx
  constructor
  · intro hfix
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p ^ n)
    have hpow : ζ ^ c.val = ζ ^ 1 := by rw [← hspec ζ hζ.pow_eq_one, hfix ζ hζ.pow_eq_one, pow_one]
    have hmod :=
      (hζ.isOfFinOrder (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).pow_eq_pow_iff_modEq.mp hpow
    rw [← hζ.eq_orderOf] at hmod
    have hc : c = 1 := by
      rw [← ZMod.natCast_zmod_val c, ← Nat.cast_one (R := ZMod (p ^ n)),
        ZMod.natCast_eq_natCast_iff]
      exact hmod
    exact hc
  · intro hc x hx
    have hval : c = 1 := hc
    rw [hspec x hx, hval, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hx, pow_one]

variable (hd : 0 < d) (hdyadic : p = 2 → 2 ≤ d)
  (hroot : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ d))
  (hnext : ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ (d + 1)))

include hd hdyadic hroot hnext in
/-- At the exact root-of-unity depth `d`, the image of the full cyclotomic character is the
principal unit group `1 + p ^ d ℤ_p`. -/
theorem range_cyclotomicTowerCharacter_eq_unitsPrincipal :
    (cyclotomicTowerCharacter p K Ω).range = unitsPrincipal p d := by
  have : NeZero (p : K) := by
    obtain ⟨ζ, hζ⟩ := hroot
    exact ⟨fun h ↦ hζ.neZero'.out (by rw [Nat.cast_pow, h, zero_pow hd.ne'])⟩
  rw [range_cyclotomicTowerCharacter]
  have hle := (range_localCyclotomicCharacter_le_unitsPrincipal_iff d).2 hroot
  have hnle := (range_localCyclotomicCharacter_le_unitsPrincipal_iff (d + 1)).not.mpr hnext
  obtain ⟨u, hu, hu'⟩ := not_le_iff_exists_mem_notMem.mp hnle
  refine le_antisymm hle ?_
  rw [← topologicalClosure_zpowers_eq_unitsPrincipal hd hdyadic (hle hu) hu']
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hu)
    (isClosed_range_localCyclotomicCharacter p K)

include hd hroot hnext in
/-- If `d` is the exact root-of-unity depth, adjoining the `p ^ (d + 1)`-th roots has degree
`p` over `K`. -/
theorem finrank_adjoin_pow_eq_one_succ :
    Module.finrank K (adjoin K {x : Ω | x ^ p ^ (d + 1) = 1}) = p := by
  have : NeZero (p : K) := by
    obtain ⟨ζ, hζ⟩ := hroot
    exact ⟨fun h ↦ hζ.neZero'.out (by rw [Nat.cast_pow, h, zero_pow hd.ne'])⟩
  let R := (localCyclotomicCharacter p K).range
  let U := unitsPrincipal p (d + 1)
  have hR : R ≤ unitsPrincipal p d :=
    (range_localCyclotomicCharacter_le_unitsPrincipal_iff d).2 hroot
  have hU : U ≤ unitsPrincipal p d := unitsPrincipal_antitone p d.le_succ
  have hindex : U.relIndex (unitsPrincipal p d) = p := by
    simpa only [pow_one] using relIndex_unitsPrincipal p hd 1
  have hdvd : U.relIndex R ∣ p := by
    have hmul := Subgroup.relIndex_mul_relIndex U (R ⊔ U) _ le_sup_right (sup_le hR hU)
    rw [Subgroup.relIndex_sup_right, hindex] at hmul
    exact dvd_of_mul_right_eq _ hmul
  let T := cyclotomicTower p K Ω
  let A := adjoin K {x : T | x ^ p ^ (d + 1) = 1}
  have hmap : A.map T.val = adjoin K {x : Ω | x ^ p ^ (d + 1) = 1} := by
    simp only [A, adjoin_map]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using congrArg T.val hy
    · intro hx
      refine ⟨⟨x, mem_cyclotomicTower_of_pow_eq_one hx⟩, ?_, rfl⟩
      exact T.val.injective (by simpa using hx)
  rw [← hmap, ← (A.equivMap T.val).toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index]
  simp only [A, fixingSubgroup_adjoin_pow_eq_one, Subgroup.index_comap,
    ← range_cyclotomicTowerCharacter_eq_of_normal, range_cyclotomicTowerCharacter]
  refine ((Nat.dvd_prime (Fact.out : p.Prime)).1 hdvd).resolve_left fun h ↦ hnext ?_
  exact (range_localCyclotomicCharacter_le_unitsPrincipal_iff (d + 1)).1
    (Subgroup.relIndex_eq_one.1 h)

variable [IsGalois K Ω]

include hd hdyadic hroot hnext in
/-- An intermediate field inside the cyclotomic tower is in the first layer exactly when every
`p`-th power of a `K`-automorphism of `Ω` fixes it. -/
theorem le_adjoin_pow_eq_one_succ_iff {E : IntermediateField K Ω} (hE : E ≤ cyclotomicTower p K Ω) :
    E ≤ adjoin K {x : Ω | x ^ p ^ (d + 1) = 1} ↔ ∀ σ : Gal(Ω/K), σ ^ p ∈ E.fixingSubgroup := by
  let χ := (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut Gal(Ω/K) Ω)
  have hr : χ.range = unitsPrincipal p d :=
    (range_cyclotomicTowerCharacter_eq_of_normal p K Ω).symm.trans
      (range_cyclotomicTowerCharacter_eq_unitsPrincipal hd hdyadic hroot hnext)
  have hker : χ.ker ≤ E.fixingSubgroup := by
    rw [← fixingSubgroup_cyclotomicTower (p := p) K]
    exact fixingSubgroup_antitone hE
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin K {x : Ω | x ^ p ^ (d + 1) = 1}),
    le_fixedField_iff_le_fixingSubgroup,
    fixingSubgroup_adjoin_pow_eq_one]
  have hmap : χ.range.map (powMonoidHom p) = unitsPrincipal p (d + 1) := by
    rw [hr, map_powMonoidHom_unitsPrincipal hd hdyadic]
  constructor
  · intro h σ
    apply h
    rw [Subgroup.mem_comap, ← hmap, map_pow]
    exact Subgroup.mem_map.2 ⟨χ σ, ⟨σ, rfl⟩, rfl⟩
  · intro h σ hσ
    have hmem : χ σ ∈ χ.range.map (powMonoidHom p) := hmap.symm ▸ hσ
    obtain ⟨_, ⟨τ, rfl⟩, heq⟩ := Subgroup.mem_map.1 hmem
    have hχ : χ (σ / τ ^ p) = 1 := by
      rw [map_div, map_pow, ← heq, powMonoidHom_apply, div_self']
    simpa using E.fixingSubgroup.mul_mem (hker (MonoidHom.mem_ker.2 hχ)) (h τ)

include hd hdyadic hroot hnext in
/-- Every subfield of the cyclotomic tower fixed by all `p`-th powers of automorphisms is the
base or the first degree-`p` layer. -/
theorem eq_bot_or_eq_adjoin_pow_eq_one_succ {E : IntermediateField K Ω}
    (hE : E ≤ cyclotomicTower p K Ω) (hpow : ∀ σ : Gal(Ω/K), σ ^ p ∈ E.fixingSubgroup) :
    E = ⊥ ∨ E = adjoin K {x : Ω | x ^ p ^ (d + 1) = 1} := by
  have hle := (le_adjoin_pow_eq_one_succ_iff hd hdyadic hroot hnext hE).2 hpow
  have hdegree := finrank_adjoin_pow_eq_one_succ (Ω := Ω) hd hroot hnext
  have hdiv := finrank_dvd_of_le_right hle
  rw [hdegree] at hdiv
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdiv with hone | hp
  · exact Or.inl (finrank_eq_one_iff.1 hone)
  · have : FiniteDimensional K (adjoin K {x : Ω | x ^ p ^ (d + 1) = 1}) :=
      Module.finite_of_finrank_pos (hdegree.symm ▸ (Fact.out : p.Prime).pos)
    exact Or.inr (eq_of_le_of_finrank_eq hle (hp.trans hdegree.symm))

end TauCeti

namespace IntermediateField

open TauCeti TauCeti.ContCohomology

variable {p d : ℕ} [Fact p.Prime] {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
  [∀ n : ℕ, HasEnoughRootsOfUnity Ω (p ^ n)]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [DistribMulAction Gal(Ω/F) V] [ContinuousSMul Gal(Ω/F) V]

/-- A cocycle field with coefficients killed by `p` meets the cyclotomic tower either in the
base or in the first degree-`p` layer. Here `d` is the exact root-of-unity depth of the base. -/
theorem cocycleField_inf_cyclotomicTower_eq_bot_or_eq_adjoin_pow_eq_one_succ
    (K : IntermediateField F Ω) [IsGalois K Ω] (hV : ∀ (σ : K.fixingSubgroup) (v : V), σ • v = v)
    (x : H1 Gal(Ω/F) V) (hpV : ∀ v : V, p • v = 0) (hd : 0 < d) (hdyadic : p = 2 → 2 ≤ d)
    (hroot : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ d))
    (hnext : ¬ ∃ ζ : K, IsPrimitiveRoot ζ (p ^ (d + 1))) :
    K.cocycleField hV x ⊓ cyclotomicTower p K Ω = ⊥ ∨
      K.cocycleField hV x ⊓ cyclotomicTower p K Ω = adjoin K {z : Ω | z ^ p ^ (d + 1) = 1} := by
  exact eq_bot_or_eq_adjoin_pow_eq_one_succ hd hdyadic hroot hnext inf_le_right fun σ ↦
    fixingSubgroup_antitone inf_le_left (K.pow_mem_fixingSubgroup_cocycleField hV hpV x σ)

end IntermediateField
