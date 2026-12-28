/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.RingTheory.MilnorK.Basic
import TauCeti.FieldTheory.MilnorK.PDivisible
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.LocalField.EqualCharacteristic
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Functoriality
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Nondegeneracy
import TauCeti.RingTheory.MilnorK.Divisible
import TauCeti.RingTheory.MilnorK.Transfer.Tower
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-!
# The norm-residue kernel is the maximal divisible subgroup of `K₂`

Let `K` be a nonarchimedean local field of any characteristic, with `w = #μ(K)` roots of unity, and
let `U(K)` be the kernel of the full norm-residue map `h_K : K₂(K) → μ(K)`. This file proves that
`U(K)` is **divisible**, and hence that

`U(K) = w K₂(K) = ⋂_{m ≥ 1} m K₂(K) = Div(K₂(K))`,

where `Div` is the maximal divisible subgroup. So `K₂(K) ≃ Div(K₂(K)) ⊕ ℤ/w`, and a class in `K₂(K)`
is divisible by `m ≠ 0` exactly when its norm-residue symbol is. This is the part of Moore's theorem
that concerns divisibility; it includes divisibility by the residue characteristic in mixed
characteristic. The remaining assertion of that theorem, that `U(K)` is torsion-free, is not proved
here.

By Tate's theorem `U(K) = w K₂(K)` (`TauCeti.SymbolGroup.normResidueHom_eq_zero_iff`). Let `ℓ` be a
prime.

* If `ℓ ∣ w`, then a section of `h_K` writes every class of `K₂(K)` as the sum of a class killed by
  `w` and a class in `w K₂(K)`. Hence `w K₂(K) = w ^ 2 K₂(K) ⊆ ℓ w K₂(K)`.
* If `ℓ ∤ w` and `ℓ ≠ 0` in `K`, then `K₂(K)` itself is `ℓ`-divisible. Let `L = K(μ_ℓ)`. For
  `a, b ∈ Kˣ` the symbol `(a, b)_{L, ℓ}` is a Galois-invariant `ℓ`-th root of unity in `L`, so it is
  `1`, and `{a, b}` is divisible by `ℓ` in `K₂(L)`. As `[L : K]` is prime to `ℓ`, the transfer shows
  that `{a, b}` is divisible by `ℓ` in `K₂(K)`.
* If `ℓ = 0` in `K`, then `[K : K ^ ℓ] = ℓ`, and `K₂(K)` is `ℓ`-divisible by Bass and Tate's
  theorem (`TauCeti.MilnorK.bijective_nsmul_degree_of_rank_le`).

In degrees `n ≥ 3` the whole Milnor K-group `K_nᴹ(K)` is divisible. The only case left is a prime
`ℓ ∣ w` in degree three. Given `a, b, c ∈ Kˣ`, the group `Kˣ / (Kˣ) ^ ℓ` has order at least `ℓ ^ 2`,
so there is `b'` with `(b', c)_{K, ℓ} = 1` which is not an `ℓ`-th power, and then `a'` with
`(a', b')_{K, ℓ} = (a, b)_{K, ℓ}`. Modulo `ℓ` this gives `{a, b, c} = {a', b', c} = 0`.

## Main results

* `TauCeti.MilnorK.bijective_expChar_nsmul_degree_of_isNonarchimedeanLocalField`: if `K` has
  exponential characteristic `p`, then `K_nᴹ(K)` is uniquely `p`-divisible for `n ≥ 2`.
* `TauCeti.SymbolGroup.isDivisible_normResidueKernel`: `U(K)` is divisible.
* `TauCeti.SymbolGroup.range_nsmul_eq_normResidueKernel`,
  `TauCeti.SymbolGroup.divisibleSubgroup_eq_normResidueKernel`,
  `TauCeti.SymbolGroup.maxDivisible_eq_normResidueKernel`: the three descriptions of `U(K)`.
* `TauCeti.SymbolGroup.exists_nsmul_eq_normResidueHom_iff`: for `m ≠ 0`, a class in `K₂(K)` is
  divisible by `m` exactly when its image in `μ(K)` is.
* `TauCeti.SymbolGroup.surjective_nsmul_of_coprime`: `K₂(K)` is `m`-divisible for `m ≠ 0` prime to
  `w`.
* `TauCeti.SymbolGroup.exists_addEquiv_maxDivisible_prod_rootsOfUnity`: an isomorphism
  `K₂(K) ≃ Div(K₂(K)) ⊕ μ(K)` that sends `x` in `Div(K₂(K))` to `(x, 0)` and whose second
  component is `h_K`.
* `TauCeti.SymbolGroup.nonempty_addEquiv_maxDivisible_prod_zmod`: `K₂(K) ≃ Div(K₂(K)) ⊕ ℤ/w`.
* `TauCeti.MilnorK.surjective_nsmul_degree_of_isNonarchimedeanLocalField`: `K_nᴹ(K)` is divisible
  for `n ≥ 3`.

## References

* C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications Mathématiques de
  l'IHÉS 35 (1968), 157–222.
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Theorem 6.2.4.
-/

public section

namespace TauCeti

namespace MilnorK

/-- For a nonarchimedean local field `K` of exponential characteristic `p`, multiplication by `p` is
bijective on `K_nᴹ(K)` for every `n ≥ 2`. -/
theorem bijective_expChar_nsmul_degree_of_isNonarchimedeanLocalField (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [ExpChar K p]
    {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective fun x : degree K n ↦ p • x :=
  bijective_nsmul_degree_of_rank_le p ((Cardinal.toNat_eq_iff (expChar_ne_zero K p)).1
    (IsNonarchimedeanLocalField.finrank_fieldRange_frobenius K p)).le hn

end MilnorK

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace SymbolGroup

/-- If a prime `ℓ` does not divide the number of roots of unity of `K`, then every symbol `{a, b}`
is divisible by `ℓ` in `K₂(K)`. -/
private theorem exists_nsmul_eq_symbol_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ¬ℓ ∣ Nat.card (CommGroup.torsion Kˣ)) (a b : Kˣ) :
    ∃ y : SymbolGroup K, ℓ • y = symbol a b := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hK : (ℓ : K) = 0
  · have : CharP K ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 hK
    obtain ⟨y, hy⟩ := (MilnorK.bijective_expChar_nsmul_degree_of_isNonarchimedeanLocalField K ℓ
      le_rfl).2 ((MilnorK.degreeTwoEquiv K).symm (symbol a b))
    exact ⟨MilnorK.degreeTwoEquiv K y, by simpa using congrArg (MilnorK.degreeTwoEquiv K) hy⟩
  have : NeZero (ℓ : K) := ⟨hK⟩
  have h1 (x : K) (hx : x ^ ℓ = 1) : x = 1 := by
    by_contra hne
    exact h (IsPrimitiveRoot.of_pow_eq_one_of_ne_one hx hne).dvd_natCard_torsion_units
  -- The degree of `L = K(μ_ℓ)` over `K` is at most `ℓ - 1`, hence prime to `ℓ`.
  let L := CyclotomicField ℓ K
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {ℓ} K L
  have : IsGalois K L := IsCyclotomicExtension.isGalois {ℓ} K L
  let := algebraicExtensionValuativeRel K L
  let := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L
  have : HasEnoughRootsOfUnity L ℓ := ⟨⟨_, IsCyclotomicExtension.zeta_spec ℓ K L⟩, inferInstance⟩
  have hcop : ℓ.Coprime (Module.finrank K L) :=
    Nat.coprime_of_lt_prime Module.finrank_pos.ne'
      ((IsCyclotomicExtension.finrank_le_totient K L).trans_lt (Nat.totient_lt ℓ hℓ.one_lt)) hℓ
  -- Over `L` the symbol `{a, b}` has trivial norm-residue symbol, so it is divisible by `ℓ`.
  obtain ⟨y, hy⟩ : ∃ y : SymbolGroup L, ℓ • y = map (algebraMap K L) (symbol a b) := by
    rw [map_symbol]
    refine exists_nsmul_eq_symbol_of_normResidueSymbol_eq_one ?_
    -- This root of unity is Galois invariant, so it lies in `K`.
    obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) _).2 fun σ ↦
      algEquiv_normResidueSymbol_unitsMap_algebraMap (n := ℓ) σ a b
    have hx1 : x = 1 := h1 x <| (algebraMap K L).injective <| by
      rw [map_pow, hx, map_one]
      exact (mem_rootsOfUnity' ℓ _).1 (normResidueSymbol L ℓ _ _).property
    exact Subtype.ext (Units.ext (by rw [← hx, hx1]; simp))
  obtain ⟨z, hz⟩ := MilnorK.exists_nsmul_eq_of_nsmul_eq_degreeMap_algebraMap (E := L) hcop
    (x := (MilnorK.degreeTwoEquiv K).symm (symbol a b)) (y := (MilnorK.degreeTwoEquiv L).symm y) <|
      (MilnorK.degreeTwoEquiv L).injective <| by
        rw [map_nsmul, LinearEquiv.apply_symm_apply, MilnorK.degreeTwoEquiv_map,
          LinearEquiv.apply_symm_apply, hy]
  exact ⟨MilnorK.degreeTwoEquiv K z, by rw [← map_nsmul, hz, LinearEquiv.apply_symm_apply]⟩

/-- If a prime `ℓ` does not divide the number of roots of unity of `K`, then `K₂(K)` is
`ℓ`-divisible. -/
private theorem surjective_nsmul_of_prime_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ¬ℓ ∣ Nat.card (CommGroup.torsion Kˣ)) :
    Function.Surjective fun x : SymbolGroup K ↦ ℓ • x := by
  intro x
  induction x using SymbolGroup.induction_on with
  | symbol a b => exact exists_nsmul_eq_symbol_of_not_dvd hℓ h a b
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, smul_add _ _ _⟩

variable (K) in
/-- **The norm-residue kernel is `w K₂(K)`**, where `w` is the number of roots of unity of `K`. -/
theorem range_nsmul_eq_normResidueKernel :
    (nsmulAddMonoidHom (α := SymbolGroup K) (Nat.card (CommGroup.torsion Kˣ))).range =
      normResidueKernel K := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, mem_normResidueKernel_iff,
    normResidueHom_eq_zero_iff]

variable (K) in
/-- **The norm-residue kernel is divisible.** For every nonarchimedean local field `K`, the kernel
`U(K)` of the full norm-residue map `K₂(K) → μ(K)` is a divisible group. -/
theorem isDivisible_normResidueKernel : (normResidueKernel K).IsDivisible := by
  rw [AddSubgroup.isDivisible_def]
  refine fun m hm x hx ↦ exists_mem_nsmul_eq_of_forall_prime
    (S := (normResidueKernel K : Set (SymbolGroup K))) (fun ℓ hℓ x hx ↦ ?_) (Nat.pos_of_ne_zero hm)
    x hx
  obtain ⟨y, rfl⟩ := normResidueHom_eq_zero_iff.1 (mem_normResidueKernel_iff.1 hx)
  by_cases h : ℓ ∣ Nat.card (CommGroup.torsion Kˣ)
  · -- Subtracting from `y` a class killed by `w`, we may take `y ∈ U(K) = w K₂(K)`.
    obtain ⟨-, s, hs, -⟩ := exists_normResidueHom_comp_eq_id (K := K)
    obtain ⟨z, hz⟩ := (normResidueHom_eq_zero_iff (n := Nat.card (CommGroup.torsion Kˣ))
      (x := y - s (normResidueHom K _ y))).1 (by
        rw [map_sub, ← AddMonoidHom.comp_apply, hs, AddMonoidHom.id_apply, sub_self])
    obtain ⟨c, hc⟩ := h
    refine ⟨Nat.card (CommGroup.torsion Kˣ) • c • z, nsmul_mem_normResidueKernel _, ?_⟩
    rw [smul_comm ℓ, smul_smul ℓ, ← hc, hz, smul_sub, ← map_nsmul,
      nsmul_additive_rootsOfUnity_eq_zero, map_zero, sub_zero]
  · obtain ⟨z, rfl⟩ := surjective_nsmul_of_prime_of_not_dvd hℓ h y
    exact ⟨_, nsmul_mem_normResidueKernel z, smul_comm _ _ _⟩

variable (K) in
/-- **The norm-residue kernel is the maximal divisible subgroup** of `K₂(K)`. -/
theorem maxDivisible_eq_normResidueKernel :
    AddCommGroup.maxDivisible (SymbolGroup K) = normResidueKernel K := by
  have h := isDivisible_normResidueKernel K
  rw [normResidueKernel_def] at h ⊢
  exact AddMonoidHom.maxDivisible_eq_ker _ AddCommGroup.maxDivisible_eq_bot_of_finite h

variable (K) in
/-- **The norm-residue kernel is the subgroup `⋂_{m ≥ 1} m K₂(K)`** of infinitely divisible
classes. -/
theorem divisibleSubgroup_eq_normResidueKernel :
    AddCommGroup.divisibleSubgroup (SymbolGroup K) = normResidueKernel K := by
  have h := isDivisible_normResidueKernel K
  rw [normResidueKernel_def] at h ⊢
  exact AddMonoidHom.divisibleSubgroup_eq_ker _
    (AddCommGroup.divisibleSubgroup_eq_bot_of_exponentExists .of_finite) h

/-- **Divisibility in `K₂(K)` is detected by the norm-residue map.** For `m ≠ 0`, a class in `K₂(K)`
is divisible by `m` exactly when its image under the full norm-residue map `K₂(K) → μ(K)` is. -/
theorem exists_nsmul_eq_normResidueHom_iff {m : ℕ} (hm : m ≠ 0) {x : SymbolGroup K} :
    (∃ η, m • η = normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) x) ↔ ∃ y, m • y = x := by
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨_, by rw [← hy, map_nsmul]⟩⟩
  obtain ⟨z, rfl⟩ := normResidueHom_surjective η
  obtain ⟨y, -, hy⟩ := AddSubgroup.isDivisible_def.1 (isDivisible_normResidueKernel K) m hm
    (x - m • z) (by rw [mem_normResidueKernel_iff, map_sub, map_nsmul, hη, sub_self])
  exact ⟨y + z, by rw [smul_add, hy, sub_add_cancel]⟩

/-- If `m ≠ 0` is prime to the number of roots of unity of `K`, then `K₂(K)` is `m`-divisible. -/
theorem surjective_nsmul_of_coprime {m : ℕ} (hm : m ≠ 0)
    (h : m.Coprime (Nat.card (CommGroup.torsion Kˣ))) :
    Function.Surjective fun x : SymbolGroup K ↦ m • x := fun x ↦ by
  refine (exists_nsmul_eq_normResidueHom_iff hm).1 ?_
  have hcard : (Nat.card (Additive (rootsOfUnity (Nat.card (CommGroup.torsion Kˣ)) K))).Coprime
      m := by
    rw [Nat.card_congr Additive.toMul, HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    exact h.symm
  simpa only [nsmulCoprime_apply] using (nsmulCoprime hcard).surjective (normResidueHom K _ x)

variable (K) in
/-- **The splitting of `K₂` of a local field by the norm-residue map.** There is an isomorphism of
`K₂(K)` with the direct sum of its maximal divisible subgroup and the group `μ(K)` of roots of unity
which sends `x` in the maximal divisible subgroup to `(x, 0)` and whose second component is the full
norm-residue map. The proof chooses a complement of the maximal divisible subgroup; uniqueness of
the isomorphism, which would follow from that subgroup being torsion-free, is not proved here. -/
theorem exists_addEquiv_maxDivisible_prod_rootsOfUnity :
    ∃ e : SymbolGroup K ≃+ AddCommGroup.maxDivisible (SymbolGroup K) ×
        Additive (rootsOfUnity (Nat.card (CommGroup.torsion Kˣ)) K),
      (∀ x : AddCommGroup.maxDivisible (SymbolGroup K), e x = (x, 0)) ∧
        ∀ x, (e x).2 = normResidueHom K _ x :=
  (AddCommGroup.isDivisible_maxDivisible _).exists_addEquiv_prod_of_ker_eq
    normResidueHom_surjective (normResidueKernel_def.symm.trans
      (maxDivisible_eq_normResidueKernel K).symm)

variable (K) in
/-- **The structure of `K₂` of a local field.** The group `K₂(K)` is noncanonically the direct sum
of its maximal divisible subgroup and a cyclic group of order `w`, the number of roots of unity of
`K`. The isomorphism of `TauCeti.SymbolGroup.exists_addEquiv_maxDivisible_prod_rootsOfUnity` is tied
to the norm-residue map. -/
theorem nonempty_addEquiv_maxDivisible_prod_zmod :
    Nonempty (SymbolGroup K ≃+ AddCommGroup.maxDivisible (SymbolGroup K) ×
      ZMod (Nat.card (CommGroup.torsion Kˣ))) := by
  obtain ⟨e, -⟩ := exists_addEquiv_maxDivisible_prod_rootsOfUnity K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Nat.card (CommGroup.torsion Kˣ))
  exact ⟨e.trans (.prodCongr (.refl _) (hζ.isUnit_unit (NeZero.ne _)).zmodEquivRootsOfUnity.symm)⟩

end SymbolGroup

namespace MilnorK

/-- **Divisibility of higher Milnor K-groups.** For a nonarchimedean local field `K` of either
characteristic and `n ≥ 3`, the group `K_nᴹ(K)` is divisible. -/
theorem surjective_nsmul_degree_of_isNonarchimedeanLocalField {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (hm : m ≠ 0) : Function.Surjective fun x : degree K n ↦ m • x := by
  suffices h : ∀ ℓ : ℕ, ℓ.Prime → Function.Surjective fun x : degree K n ↦ ℓ • x from fun x ↦ by
    simpa using exists_mem_nsmul_eq_of_forall_prime (S := Set.univ)
      (fun ℓ hℓ x _ ↦ by simpa using h ℓ hℓ x) (Nat.pos_of_ne_zero hm) x (Set.mem_univ x)
  intro ℓ hℓ
  by_cases h : ℓ ∣ Nat.card (CommGroup.torsion Kˣ)
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have : HasEnoughRootsOfUnity K ℓ := .of_dvd K h
    refine surjective_nsmul_degree_of_forall_symbol (fun l hl ↦ ?_) hn
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl
    -- Choose `b'` with `(b', c) = 1` and `(-, b')` nontrivial, hence onto the group `μ_ℓ` of prime
    -- order, and then `a'` with `(a', b') = (a, b)`.
    obtain ⟨b', hbc, hb'⟩ :=
      exists_normResidueSymbol_eq_one_and_notMem_powerSubgroup (n := ℓ) hℓ.ne_one c
    obtain ⟨e, he⟩ : ∃ e, normResidueSymbol K ℓ e b' ≠ 1 := by
      simpa using mt (forall_normResidueSymbol_eq_one_iff_right b').1 hb'
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_prime_card
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity K ℓ) he (g' := normResidueSymbol K ℓ a b))
    obtain ⟨a', hab⟩ : ∃ a', normResidueSymbol K ℓ a' b' = normResidueSymbol K ℓ a b :=
      ⟨e ^ k, by rw [normResidueSymbol_zpow_left, hk]⟩
    -- `{a, b} = {a', b'} + ℓ y` and `{b', c} = ℓ z`.
    obtain ⟨y, hy⟩ := SymbolGroup.normResidueHom_eq_zero_iff (n := ℓ)
      (x := SymbolGroup.symbol a b - SymbolGroup.symbol a' b') |>.1 (by simp [hab])
    obtain ⟨z, hz⟩ := SymbolGroup.exists_nsmul_eq_symbol_of_normResidueSymbol_eq_one hbc
    have hy' := congrArg (fun x ↦ ((degreeTwoEquiv K).symm x : MilnorK K)) hy
    have hz' := congrArg (fun x ↦ ((degreeTwoEquiv K).symm x : MilnorK K)) hz
    simp only [map_nsmul, map_sub, Submodule.coe_smul_of_tower, Submodule.coe_sub,
      coe_degreeTwoEquiv_symm_symbol] at hy' hz'
    refine ⟨(degreeTwoEquiv K).symm y * ofUnit c + ofUnit a' * (degreeTwoEquiv K).symm z,
      add_mem (SetLike.GradedMul.mul_mem (Submodule.coe_mem _) (ofUnit_mem_degree_one c))
        (SetLike.GradedMul.mul_mem (i := 1) (j := 2) (ofUnit_mem_degree_one a')
          (Submodule.coe_mem _)), ?_⟩
    rw [smul_add, ← smul_mul_assoc, hy', ← mul_smul_comm, hz', symbol_cons, symbol_cons,
      symbol_cons, symbol_nil]
    noncomm_ring
  · refine surjective_nsmul_degree_of_forall_symbol (k := 2) (fun l hl ↦ ?_) (by omega)
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨y, hy⟩ := SymbolGroup.surjective_nsmul_of_coprime hℓ.ne_zero
      (hℓ.coprime_iff_not_dvd.2 h) (SymbolGroup.symbol a b)
    exact ⟨(degreeTwoEquiv K).symm y, Submodule.coe_mem _, by
      simpa [symbol_cons] using congrArg (fun x ↦ ((degreeTwoEquiv K).symm x : MilnorK K)) hy⟩

end MilnorK

end TauCeti
