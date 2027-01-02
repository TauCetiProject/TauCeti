/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Boundary
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Basic

/-!
# The norm-residue map and the tame boundary

Let `K` be a nonarchimedean local field with residue field `𝓀[K]` of cardinality `q` and residue
characteristic `p`, let `∂ : K₂(K) → 𝓀[K]ˣ` be its tame boundary
(`TauCeti.SymbolGroup.tameBoundary`) and `ω : 𝓀[K]ˣ → 𝒪[K]ˣ` the Teichmüller lift. If `K` contains
the `n`-th roots of unity and `n` is prime to `p`, then the norm-residue map `h_n : K₂(K) → μ_n(K)`
is

`h_n(x) = ω(∂ x) ^ (-(q - 1) / n)`.

The sign comes from the normalizations `∂{u, π} = ū` and `(π, u)_n = ω(ū) ^ ((q - 1) / n)`, for a
uniformizer `π` and a unit `u`, and the skew symmetry of the norm-residue symbol.

For `n = q - 1` the formula says that `h_{q-1}` followed by `ω⁻¹ : μ_{q-1}(K) ≃ 𝓀[K]ˣ` is `∂⁻¹`. The
full norm-residue map `h_K : K₂(K) → μ(K)` satisfies `h_K(x) ^ (p ^ a) = h_{q-1}(x)`, where `p ^ a`
is the number of roots of unity of `p`-power order in `K`. Hence the kernel `U(K)` of `h_K` lies in
the tame kernel, and `h_K` induces an isomorphism from the quotient of the tame kernel by `U(K)`
onto `μ_{p^∞}(K)`. In particular `U(K)` is the tame kernel if `K` has characteristic `p`. For
`K = ℚ₂` it is not: there the tame kernel is the whole of `K₂(K)`, since `𝓀[K]ˣ` is trivial, and
`U(K)` has index two in it.

## Main results

* `TauCeti.SymbolGroup.coe_normResidueHom_eq_zpow_neg`: the tame formula
  `h_n(x) = ω(∂ x) ^ (-(q - 1) / n)`.
* `TauCeti.SymbolGroup.normResidueHom_eq_zero_iff_nsmul_tameBoundary_eq_zero`: `h_n(x) = 1` exactly
  when `(∂ x) ^ ((q - 1) / n) = 1`.
* `TauCeti.SymbolGroup.coe_normResidueHom_natCard_residueField_sub_one`: `h_{q-1}(x) = ω(∂ x)⁻¹`.
* `TauCeti.SymbolGroup.coe_normResidueHom_pow_natCard_pPowerRootsOfUnity`:
  `h_K(x) ^ (p ^ a) = ω(∂ x)⁻¹`.
* `TauCeti.SymbolGroup.normResidueKernel_le_tameKernel`: `U(K)` lies in the tame kernel.
* `TauCeti.SymbolGroup.map_normResidueHom_tameKernel`,
  `TauCeti.SymbolGroup.relIndex_normResidueKernel_tameKernel`: `h_K` maps the tame kernel onto
  `μ_{p^∞}(K)`, so `U(K)` has index `p ^ a` in it.
* `TauCeti.SymbolGroup.normResidueKernel_eq_tameKernel_iff`,
  `TauCeti.SymbolGroup.normResidueKernel_eq_tameKernel_of_natCast_eq_zero`: `U(K)` is the tame
  kernel exactly when `μ_{p^∞}(K)` is trivial, and so in equal characteristic.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Lemma 6.3 and Theorem 6.2.4.
* J.-P. Serre, *Local Fields*, Chapter XIV, §3.
-/

public section

noncomputable section

open IsLocalRing ValuativeRel

namespace TauCeti

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace SymbolGroup

section Tame

variable {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- **The tame formula on `K₂`.** For `n` prime to the residue characteristic, the degree-`n`
norm-residue map is `x ↦ ω(∂ x) ^ (-(q - 1) / n)`, where `∂` is the tame boundary and `ω` the
Teichmüller lift. -/
theorem coe_normResidueHom_eq_zpow_neg (hn : ¬ ringChar 𝓀[K] ∣ n) (x : SymbolGroup K) :
    ((normResidueHom K n x).toMul : Kˣ) =
      Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) (teichmuller 𝒪[K] (tameBoundary K x).toMul) ^
        (-(((Nat.card 𝓀[K] - 1) / n : ℕ) : ℤ)) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  have hmem := unitsMap_algebraMap_mem_unitFiltration_zero (K := K)
  let φ : SymbolGroup K →+ Additive Kˣ :=
    (rootsOfUnity n K).subtype.toAdditive.comp (normResidueHom K n)
  let ψ : SymbolGroup K →+ Additive Kˣ :=
    ((zpowGroupHom (-(((Nat.card 𝓀[K] - 1) / n : ℕ) : ℤ))).comp
      ((Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K)).comp (teichmuller 𝒪[K]))).toAdditive.comp
        (tameBoundary K)
  suffices h : φ = ψ from congrArg Additive.toMul (DFunLike.congr_fun h x)
  refine addMonoidHom_ext_of_isUniformizer hπ (fun u w ↦ ?_) fun u ↦ ?_
  · simp [φ, ψ, normResidueSymbol_eq_one_of_mem_unitFiltration_zero hn (hmem u) (hmem w)]
  · simp [φ, ψ, normResidueSymbol_swap π, tameBoundary_symbol_uniformizer hπ,
      coe_normResidueSymbol_uniformizer hn hπ (hmem u), -Int.natCast_ediv]

/-- For `n` prime to the residue characteristic, the degree-`n` norm-residue map is trivial on
`x ∈ K₂(K)` exactly when the `(q - 1) / n`-th power of the tame boundary of `x` is trivial. -/
theorem normResidueHom_eq_zero_iff_nsmul_tameBoundary_eq_zero (hn : ¬ ringChar 𝓀[K] ∣ n)
    {x : SymbolGroup K} :
    normResidueHom K n x = 0 ↔ ((Nat.card 𝓀[K] - 1) / n) • tameBoundary K x = 0 := by
  rw [← toMul_eq_one, ← OneMemClass.coe_eq_one, coe_normResidueHom_eq_zpow_neg hn, zpow_neg,
    inv_eq_one, zpow_natCast, ← map_pow, ← map_pow,
    map_eq_one_iff (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K))
      (Units.map_injective (IsFractionRing.injective 𝒪[K] K)),
    map_eq_one_iff _ (teichmuller_injective _), ← toMul_nsmul, toMul_eq_one]

end Tame

/-- **The norm-residue map of degree `q - 1` is the inverse tame boundary**: it sends `x ∈ K₂(K)`
to `ω(∂ x)⁻¹`, for `∂` the tame boundary and `ω` the Teichmüller lift. -/
theorem coe_normResidueHom_natCard_residueField_sub_one (x : SymbolGroup K) :
    ((normResidueHom K (Nat.card 𝓀[K] - 1) x).toMul : Kˣ) =
      (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K)
        (teichmuller 𝒪[K] (tameBoundary K x).toMul))⁻¹ := by
  have hq : ¬ ringChar 𝓀[K] ∣ Nat.card 𝓀[K] - 1 := by
    simpa using isUnit_natCast_iff_not_dvd.mp (isUnit_natCast_natCard_pow_sub_one K one_ne_zero)
  rw [coe_normResidueHom_eq_zpow_neg hq,
    Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne _)), Nat.cast_one, zpow_neg_one]

private theorem inv_teichmuller_tameBoundary_eq_one_iff {x : SymbolGroup K} :
    (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K)
      (teichmuller 𝒪[K] (tameBoundary K x).toMul))⁻¹ = 1 ↔ x ∈ tameKernel K := by
  have hinj : Function.Injective (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K)) :=
    Units.map_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)
  rw [inv_eq_one, map_eq_one_iff _ hinj, map_eq_one_iff _ (teichmuller_injective 𝒪[K]),
    toMul_eq_one, mem_tameKernel_iff]

variable (K) in
/-- The kernel of the norm-residue map of degree `q - 1` is the tame kernel. -/
theorem ker_normResidueHom_natCard_residueField_sub_one :
    (normResidueHom K (Nat.card 𝓀[K] - 1)).ker = tameKernel K := by
  ext x
  rw [AddMonoidHom.mem_ker, ← toMul_eq_one, ← OneMemClass.coe_eq_one,
    coe_normResidueHom_natCard_residueField_sub_one, inv_teichmuller_tameBoundary_eq_one_iff]

variable (K) in
/-- The norm-residue kernel is contained in the tame kernel. -/
theorem normResidueKernel_le_tameKernel : normResidueKernel K ≤ tameKernel K :=
  normResidueKernel_le_ker_normResidueHom.trans
    (ker_normResidueHom_natCard_residueField_sub_one K).le

/-- **The full norm-residue map and the tame boundary.** Let `p` be the residue characteristic and
let `p ^ a` be the number of roots of unity of `p`-power order in `K`. Then
`h_K(x) ^ (p ^ a) = ω(∂ x)⁻¹` for the full norm-residue map `h_K : K₂(K) → μ(K)`. -/
theorem coe_normResidueHom_pow_natCard_pPowerRootsOfUnity (x : SymbolGroup K) :
    ((normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) x).toMul : Kˣ) ^
        Nat.card (pPowerRootsOfUnity (ringChar 𝓀[K]) K) =
      (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K)
        (teichmuller 𝒪[K] (tameBoundary K x).toMul))⁻¹ := by
  have hdvd : Nat.card 𝓀[K] - 1 ∣ Nat.card (CommGroup.torsion Kˣ) :=
    ⟨_, natCard_torsion_units K⟩
  rw [← coe_normResidueHom_natCard_residueField_sub_one,
    ← rootsOfUnityPowOfDvd_normResidueHom hdvd, coe_rootsOfUnityPowOfDvd_apply,
    Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne _)) (natCard_torsion_units K)]

/-- A class in `K₂(K)` lies in the tame kernel exactly when its image under the full norm-residue
map is a root of unity of `p`-power order, for `p` the residue characteristic. -/
theorem mem_tameKernel_iff_normResidueHom_mem_pPowerRootsOfUnity {x : SymbolGroup K} :
    x ∈ tameKernel K ↔
      ((normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) x).toMul : Kˣ) ∈
        pPowerRootsOfUnity (ringChar 𝓀[K]) K := by
  have : Fact (ringChar 𝓀[K]).Prime := ⟨CharP.prime_ringChar 𝓀[K]⟩
  rw [← inv_teichmuller_tameBoundary_eq_one_iff,
    ← coe_normResidueHom_pow_natCard_pPowerRootsOfUnity]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h⟩ :
    pPowerRootsOfUnity (ringChar 𝓀[K]) K)))⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (CommGroup.primaryComponent.isPGroup (G := Kˣ)
    (p := ringChar 𝓀[K]))
  exact (mem_pPowerRootsOfUnity_iff _ K _).2 ⟨a, ha ▸ h⟩

variable (K) in
/-- The full norm-residue map sends the tame kernel onto the group of roots of unity of `p`-power
order, for `p` the residue characteristic. -/
theorem map_normResidueHom_tameKernel :
    (tameKernel K).map (normResidueHom K (Nat.card (CommGroup.torsion Kˣ))) =
      ((pPowerRootsOfUnity (ringChar 𝓀[K]) K).subgroupOf (rootsOfUnity _ K)).toAddSubgroup := by
  ext η
  obtain ⟨x, rfl⟩ := normResidueHom_surjective η
  rw [Additive.mem_toAddSubgroup, Subgroup.mem_subgroupOf,
    ← mem_tameKernel_iff_normResidueHom_mem_pPowerRootsOfUnity]
  refine ⟨?_, AddSubgroup.mem_map_of_mem _⟩
  rintro ⟨y, hy, hyx⟩
  rw [SetLike.mem_coe, mem_tameKernel_iff_normResidueHom_mem_pPowerRootsOfUnity, hyx] at hy
  exact mem_tameKernel_iff_normResidueHom_mem_pPowerRootsOfUnity.2 hy

variable (K) in
/-- **The index of the norm-residue kernel in the tame kernel** is the number of roots of unity of
`p`-power order in `K`, for `p` the residue characteristic. -/
theorem relIndex_normResidueKernel_tameKernel :
    (normResidueKernel K).relIndex (tameKernel K) =
      Nat.card (pPowerRootsOfUnity (ringChar 𝓀[K]) K) := by
  rw [normResidueKernel_def, AddSubgroup.relIndex_ker, map_normResidueHom_tameKernel]
  have hle : pPowerRootsOfUnity (ringChar 𝓀[K]) K ≤
      rootsOfUnity (Nat.card (CommGroup.torsion Kˣ)) K := fun ζ hζ ↦
    (mem_rootsOfUnity _ _).2 <| congrArg Subtype.val <| pow_card_eq_one' (x :=
      (⟨ζ, (torsion_units_eq_rootsOfUnity_sup_pPowerRootsOfUnity K).ge (le_sup_right (a :=
        rootsOfUnity _ K) hζ)⟩ : CommGroup.torsion Kˣ))
  -- `Subgroup.toAddSubgroup` does not change the underlying set.
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv

variable (K) in
/-- The norm-residue kernel is the whole tame kernel exactly when `K` contains no nontrivial root of
unity of `p`-power order, for `p` the residue characteristic. -/
theorem normResidueKernel_eq_tameKernel_iff :
    normResidueKernel K = tameKernel K ↔ pPowerRootsOfUnity (ringChar 𝓀[K]) K = ⊥ := by
  rw [← Subgroup.card_eq_one, ← relIndex_normResidueKernel_tameKernel, AddSubgroup.relIndex_eq_one]
  exact ⟨fun h ↦ h.ge, fun h ↦ (normResidueKernel_le_tameKernel K).antisymm h⟩

/-- **In equal characteristic the norm-residue kernel is the tame kernel.** -/
theorem normResidueKernel_eq_tameKernel_of_natCast_eq_zero
    (hpK : ((ringChar 𝓀[K] : ℕ) : K) = 0) : normResidueKernel K = tameKernel K :=
  (normResidueKernel_eq_tameKernel_iff K).2
    (pPowerRootsOfUnity_eq_bot_of_natCast_eq_zero (CharP.prime_ringChar 𝓀[K]) hpK)

end SymbolGroup

end TauCeti
