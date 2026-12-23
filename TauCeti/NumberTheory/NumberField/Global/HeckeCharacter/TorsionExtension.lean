/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteOrder
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.UnitCongruence
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Extending characters of idelic roots of unity to finite-order Hecke characters

Let `K` be a number field, `n ≥ 1` and `μ_n(𝔸_K)` the group of `n`-torsion ideles. A continuous
character `ω : μ_n(𝔸_K) → S¹` that is trivial on `μ_n(K)` is the restriction of a finite-order
Hecke character exactly when `ω` is trivial on `μ_n(K_w)` for every complex place `w`
(`TauCeti.GlobalNumberFields.HeckeCharacter.exists_isFiniteOrder_forall_apply_mk_eq_iff`). There is
no condition at the real places. This statement is a step in the proof of Tate's theorem
`H²(G_K, ℚ/ℤ) = 0`.

The condition is necessary, because a finite-order Hecke character has open kernel, and an open
subgroup of the idele group contains `K_wˣ` for every complex place `w`.

For the converse, the hypothesis at the complex places gives a modulus `𝔪` such that `ω` is trivial
on the `n`-torsion ideles that are congruent to `1` modulo `𝔪` and positive at the real places. By
Chevalley's theorem (`NumberField.Units.exists_isOpen_levelUnits_le`) there is a smaller open
subgroup `V` of the idele group with the following property: if `e` is a unit of `𝓞 K` and `e ^ n`
lies in `V`, then `e = η a` with `η ∈ μ_n(K)` and `a` congruent to `1` modulo `𝔪` and totally
positive. So `ω` is trivial on `μ_n(𝔸_K) ∩ Kˣ V`: if `ζ = x v`, then `x` is a unit, `x ^ n = v⁻ⁿ`
lies in `V`, and `ω ζ = ω η * ω (a v) = 1`. The group `ℂˣ` is divisible, so `ω` extends to a
character of the idele group that is trivial on `Kˣ V`. Its kernel is open, so its order is finite.

For `K = ℚ` and `n = 2`, the product of the signs of the real and the `2`-adic component is trivial
on `±1`. It is the restriction of the quadratic Hecke character of conductor `4 ∞`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_isFiniteOrder_forall_apply_mk_eq_iff`: the
  criterion for the extension of a character of `μ_n(𝔸_K) / μ_n(K)` to a finite-order Hecke
  character.

## References

* S. Patrikis, *Variations on a theorem of Tate*, Mem. Amer. Math. Soc. 258 (2019), Lemma 2.3.6.
* C. Chevalley, *Deux théorèmes d'arithmétique*, J. Math. Soc. Japan 3 (1951), 36–44.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Topology
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- The idele that an `n`-th root of unity `u` of the completion at `w` defines is the idele with
component `u` at `w`. -/
private theorem coe_restrictRootsOfUnity_ofCompletion {n : ℕ} (w : InfinitePlace K)
    (u : rootsOfUnity n w.Completion) :
    (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n u : IdeleGroup (𝓞 K) K) =
      IdeleGroup.ofCompletion (𝓞 K) K w u :=
  Units.ext <| by
    rw [restrictRootsOfUnity_coe_apply, IdeleGroup.ofCompletion, Units.coe_map]

/-- A continuous character of the `n`-torsion ideles that is trivial at the complex places is
trivial on the `n`-torsion ideles in some idele congruence subgroup. -/
private theorem exists_modulus_forall_apply_eq_one {n : ℕ} [NeZero n]
    (ω : rootsOfUnity n 𝔸[K] →ₜ* Circle)
    (hω : ∀ w : InfinitePlace K, w.IsComplex → ∀ u : rootsOfUnity n w.Completion,
      ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n u) = 1) :
    ∃ 𝔪 : Modulus K, ∀ ζ : rootsOfUnity n 𝔸[K],
      (ζ : IdeleGroup (𝓞 K) K) ∈ ideleCongruenceSubgroup 𝔪 → ω ζ = 1 := by
  classical
  have hpow (ζ : rootsOfUnity n 𝔸[K]) : ω ζ ^ n = 1 := by
    rw [← map_pow, show ζ ^ n = 1 from Subtype.ext ζ.property, map_one]
  -- as a character into `ℂˣ`, `ω` has finite order, so its kernel is open
  let ω' : rootsOfUnity n 𝔸[K] →ₜ* ℂˣ :=
    ⟨Circle.toUnits.comp (ω : rootsOfUnity n 𝔸[K] →* Circle),
      Units.isEmbedding_val₀.continuous_iff.2 (continuous_subtypeVal.comp ω.continuous_toFun)⟩
  have hω' (ζ : rootsOfUnity n 𝔸[K]) : ω' ζ = Circle.toUnits (ω ζ) := rfl
  have hker : IsOpen (ω' ⁻¹' {1}) := ContinuousMonoidHom.isOpen_ker_of_isOfFinOrder <|
    (MonoidHom.isOfFinOrder_iff_exists_pow_apply_eq_one _).2 ⟨n, NeZero.pos n, fun ζ ↦ by
      rw [MonoidHom.coe_ofClass, hω', ← map_pow, hpow, map_one]⟩
  obtain ⟨O, hO, hOω⟩ := isOpen_induced_iff.1 hker
  have hO_apply (ζ : rootsOfUnity n 𝔸[K]) (hζ : (ζ : IdeleGroup (𝓞 K) K) ∈ O) : ω ζ = 1 := by
    have h : ω' ζ = 1 := hOω.le hζ
    rw [hω'] at h
    exact Circle.ext (by simpa using congrArg Units.val h)
  have hO_one : (1 : IdeleGroup (𝓞 K) K) ∈ O := hOω.ge (map_one ω')
  obtain ⟨𝔪₀, h𝔪₀⟩ :=
    exists_ideleCongruenceSubgroup_ofFiniteIdele_mem_of_mem_nhds (hO.mem_nhds hO_one)
  let 𝔪 : Modulus K := ⟨𝔪₀.finitePart, 𝔪₀.finitePart_ne_bot, Finset.univ⟩
  have h𝔪 : 𝔪₀ ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_rfl, Finset.subset_univ _⟩
  refine ⟨𝔪, fun ζ hζ ↦ ?_⟩
  -- split `ζ` into its archimedean components and its finite part
  let c (w : InfinitePlace K) : rootsOfUnity n w.Completion :=
    ⟨w.ideleInfiniteCoord (ζ : IdeleGroup (𝓞 K) K), by
      rw [mem_rootsOfUnity, ← map_pow, ζ.property, map_one]⟩
  let f : rootsOfUnity n 𝔸[K] :=
    ⟨IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K ζ), by
      rw [mem_rootsOfUnity, ← map_pow, ← map_pow, ζ.property, map_one, map_one]⟩
  have hprod : ζ = (∏ w, restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n (c w)) * f :=
    Subtype.ext <| by
      simp only [Subgroup.coe_mul, Subgroup.val_finsetProd, coe_restrictRootsOfUnity_ofCompletion]
      exact (IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele (ζ : IdeleGroup (𝓞 K) K)).symm
  rw [hprod, map_mul, map_prod, hO_apply f (h𝔪₀ _ (ideleCongruenceSubgroup_antitone h𝔪 hζ)),
    mul_one]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  by_cases hw : w.IsReal
  · -- a positive root of unity in a real completion is `1`
    have hpos := ideleCongruenceSubgroup.extensionEmbeddingOfIsReal_pos hζ (w := ⟨w, hw⟩)
      (Finset.mem_univ _)
    have hcn : ((c w : w.Completionˣ) : w.Completion) ^ n = 1 :=
      (mem_rootsOfUnity' n _).1 (c w).property
    have hc : c w = 1 := Subtype.ext <| Units.ext <|
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).injective <| by
        rw [Subgroup.coe_one, Units.val_one, map_one]
        exact (pow_eq_one_iff_of_nonneg hpos.le (NeZero.ne n)).1 (by rw [← map_pow, hcn, map_one])
    rw [hc, map_one, map_one]
  · exact hω w (InfinitePlace.not_isReal_iff_isComplex.1 hw) (c w)

/-- Some power with nonzero exponent maps every unit of `𝓞 K` into a given idele congruence
subgroup. -/
private theorem exists_forall_unitEmbedding_pow_mem (𝔪 : Modulus K) :
    ∃ N ≠ 0, ∀ a : (𝓞 K)ˣ, IdeleGroup.unitEmbedding (𝓞 K) K
      (Units.map (algebraMap (𝓞 K) K) (a ^ N)) ∈ ideleCongruenceSubgroup 𝔪 := by
  let U₁ := (ideleCongruenceSubgroup 𝔪).comap (IdeleGroup.ofFiniteIdele (𝓞 K) K)
  have hU₁ : IsOpen (U₁ : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    (isOpen_ideleCongruenceSubgroup 𝔪).preimage (IdeleGroup.continuous_ofFiniteIdele (𝓞 K) K)
  have : U₁.levelUnits.FiniteIndex := U₁.finiteIndex_levelUnits hU₁
  -- the exponent is even, so that the powers are positive at the real places
  refine ⟨U₁.levelUnits.index * 2,
    mul_ne_zero Subgroup.FiniteIndex.index_ne_zero two_ne_zero, fun a ↦ ?_⟩
  refine mem_of_isOpen_of_ofFiniteIdele_mem (isOpen_ideleCongruenceSubgroup 𝔪) (fun w hw ↦ ?_) ?_
  · rw [pow_mul, map_pow, map_pow, map_pow, Units.val_pow_eq_pow_val, map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero _).2 (Units.ne_zero _))
  · rw [IdeleGroup.toFiniteIdele_unitEmbedding, pow_mul, pow_right_comm]
    exact (Subgroup.mem_levelUnits _).1 (Subgroup.pow_index_mem U₁.levelUnits (a ^ 2))

/-- Let `ω` be a character of the `n`-torsion ideles that is trivial on the principal ones and on
those in some idele congruence subgroup. Then `ω` is trivial on the `n`-torsion ideles in `Kˣ V` for
some open subgroup `V` of the idele group. -/
private theorem exists_isOpen_forall_mem_principalSubgroup_sup_apply_eq_one {n : ℕ} [NeZero n]
    (ω : rootsOfUnity n 𝔸[K] →* Circle)
    (hω : ∀ ζ : rootsOfUnity n 𝔸[K],
      (ζ : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K → ω ζ = 1)
    {𝔪 : Modulus K} (h𝔪 : ∀ ζ : rootsOfUnity n 𝔸[K],
      (ζ : IdeleGroup (𝓞 K) K) ∈ ideleCongruenceSubgroup 𝔪 → ω ζ = 1) :
    ∃ V : Subgroup (IdeleGroup (𝓞 K) K), IsOpen (V : Set (IdeleGroup (𝓞 K) K)) ∧
      ∀ (b : IdeleGroup (𝓞 K) K) (hbn : b ∈ rootsOfUnity n 𝔸[K]),
        b ∈ IdeleGroup.principalSubgroup (𝓞 K) K ⊔ V → ω ⟨b, hbn⟩ = 1 := by
  obtain ⟨N, hN0, hN⟩ := exists_forall_unitEmbedding_pow_mem 𝔪
  -- Chevalley's theorem for the `n * N`-th powers of units
  have : (powMonoidHom (n * N) : (𝓞 K)ˣ →* (𝓞 K)ˣ).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (mul_ne_zero (NeZero.ne n) hN0)
  obtain ⟨U, hU, hUpow⟩ := NumberField.Units.exists_isOpen_levelUnits_le
    (powMonoidHom (n * N) : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  refine ⟨ideleCongruenceSubgroup 𝔪 ⊓ U.comap (IdeleGroup.toFiniteIdele (𝓞 K) K),
    (isOpen_ideleCongruenceSubgroup 𝔪).inter
      (hU.preimage (IdeleGroup.continuous_toFiniteIdele (𝓞 K) K)), ?_⟩
  intro b hbn hb
  obtain ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 hb
  have hxu : FiniteAdeleRing.unitEmbedding (𝓞 K) K x ^ n =
      (IdeleGroup.toFiniteIdele (𝓞 K) K u ^ n)⁻¹ := by
    have h := congrArg (IdeleGroup.toFiniteIdele (𝓞 K) K) ((mem_rootsOfUnity n _).1 hbn)
    rw [map_pow, map_mul, IdeleGroup.toFiniteIdele_unitEmbedding, mul_pow, map_one] at h
    exact eq_inv_of_mul_eq_one_left h
  -- `x` is a unit `e`, and `e ^ n = a ^ (n * N)` for a unit `a`
  obtain ⟨e, rfl⟩ := NumberField.Units.exists_map_algebraMap_eq_of_unitEmbedding_pow_mem
    (NeZero.ne n) (x := x) (by
      rw [hxu]
      exact inv_mem (pow_mem (ideleCongruenceSubgroup.toFiniteIdele_mem_integralUnits hu.1) n))
  obtain ⟨a, ha⟩ := hUpow (show e ^ n ∈ U.levelUnits by
    rw [Subgroup.mem_levelUnits, map_pow, map_pow, hxu]
    exact inv_mem (pow_mem (Subgroup.mem_comap.1 hu.2) n))
  -- so `e = η * a ^ N` with `η ∈ μ_n(K)`
  have hη : (e / a ^ N) ^ n = 1 := by
    rw [div_pow, ← ha, powMonoidHom_apply, ← pow_mul, mul_comm N n, div_self']
  let ζ₁ : rootsOfUnity n 𝔸[K] :=
    ⟨IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) (e / a ^ N)), by
      rw [mem_rootsOfUnity, ← map_pow, ← map_pow, hη, map_one, map_one]⟩
  have hsplit : IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) e) * u =
      ζ₁ * (IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) (a ^ N)) * u) := by
    rw [← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel]
  let ζ₂ : rootsOfUnity n 𝔸[K] :=
    ⟨IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) (a ^ N)) * u,
      (Subgroup.mul_mem_cancel_left _ ζ₁.property).1 (hsplit ▸ hbn)⟩
  have hζ : (⟨_, hbn⟩ : rootsOfUnity n 𝔸[K]) = ζ₁ * ζ₂ := Subtype.ext hsplit
  rw [hζ, map_mul, hω ζ₁ ⟨_, rfl⟩, h𝔪 ζ₂ (mul_mem (hN a) hu.1), one_mul]

/-- **Extension of characters of idelic roots of unity.** Let `K` be a number field and `n ≥ 1`. Let
`ω` be a continuous character of the group `μ_n(𝔸_K)` of `n`-torsion ideles that is trivial on the
principal ones, that is, a continuous character of `μ_n(𝔸_K) / μ_n(K)`. Then `ω` is the restriction
of a finite-order Hecke character if and only if `ω` is trivial on `μ_n(K_w)` for every complex
place `w` of `K`. -/
theorem exists_isFiniteOrder_forall_apply_mk_eq_iff {n : ℕ} [NeZero n]
    (ω : rootsOfUnity n 𝔸[K] →ₜ* Circle)
    (hω : ∀ ζ : rootsOfUnity n 𝔸[K],
      (ζ : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K → ω ζ = 1) :
    (∃ χ : HeckeCharacter K, χ.IsFiniteOrder ∧ ∀ ζ : rootsOfUnity n 𝔸[K],
      (χ (QuotientGroup.mk (ζ : IdeleGroup (𝓞 K) K)) : ℂ) = ω ζ) ↔
    ∀ w : InfinitePlace K, w.IsComplex → ∀ u : rootsOfUnity n w.Completion,
      ω (restrictRootsOfUnity (AdeleRing.ofCompletion (𝓞 K) K w) n u) = 1 := by
  refine ⟨fun ⟨χ, hχ, hχω⟩ w hw u ↦ ?_, fun hcomplex ↦ ?_⟩
  · -- the open kernel of `χ` contains the ideles that are concentrated at a complex place
    have hker := (isOpen_ker_of_isFiniteOrder hχ).preimage
      (continuous_quotient_mk' (s := QuotientGroup.leftRel (IdeleGroup.principalSubgroup (𝓞 K) K)))
    have hu : IdeleGroup.ofCompletion (𝓞 K) K w (u : w.Completionˣ) ∈
        (χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker.comap
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) :=
      ofCompletion_mem_of_isOpen hker w _
        fun hw' ↦ absurd hw (InfinitePlace.not_isComplex_iff_isReal.2 hw')
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, QuotientGroup.mk'_apply, MonoidHom.coe_ofClass] at hu
    refine Circle.ext ?_
    rw [← hχω, coe_restrictRootsOfUnity_ofCompletion, hu, Units.val_one, Circle.coe_one]
  obtain ⟨𝔪, h𝔪⟩ := exists_modulus_forall_apply_eq_one ω hcomplex
  obtain ⟨V, hV, hωV⟩ := exists_isOpen_forall_mem_principalSubgroup_sup_apply_eq_one
    (ω : rootsOfUnity n 𝔸[K] →* Circle) hω h𝔪
  obtain ⟨ψ, hψ⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (rootsOfUnity n 𝔸[K]).subtype_injective (Circle.toUnits.comp (ω : _ →* Circle))
  have hψω (ζ : rootsOfUnity n 𝔸[K]) : ψ ζ = Circle.toUnits (ω ζ) := DFunLike.congr_fun hψ ζ
  have hker : (IdeleGroup.principalSubgroup (𝓞 K) K ⊔ V) ⊓ rootsOfUnity n 𝔸[K] ≤ ψ.ker :=
    fun b hb ↦ by
      rw [MonoidHom.mem_ker, hψω ⟨b, hb.2⟩, ← MonoidHom.coe_ofClass ω, hωV b hb.2 hb.1, map_one]
  -- extend `ω` to a character of the idele class group with open kernel
  obtain ⟨θ, hθ, hθψ⟩ := MonoidHom.exists_le_ker_and_eqOn_of_inf_le_ker ψ hker
  let χ₀ : IdeleClassGroup (𝓞 K) K →* ℂˣ :=
    QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K) θ
      fun _ hx ↦ hθ (Subgroup.mem_sup_left hx)
  have hχ₀ : IsOpen (χ₀.ker : Set (IdeleClassGroup (𝓞 K) K)) :=
    Subgroup.isOpen_mono (H₁ := V.map (QuotientGroup.mk' _))
      (by
        rintro _ ⟨u, hu, rfl⟩
        exact hθ (Subgroup.mem_sup_right hu))
      (QuotientGroup.isOpenMap_coe _ hV)
  let χ : HeckeCharacter K := ⟨χ₀, χ₀.continuous_of_isOpen_ker hχ₀⟩
  have hχ (b : IdeleGroup (𝓞 K) K) : χ (QuotientGroup.mk b) = θ b := by
    simp only [χ, χ₀, ContinuousMonoidHom.coe_mk, QuotientGroup.lift_mk]
  refine ⟨χ, (isFiniteOrder_iff_isOpen_ker χ).2 hχ₀, fun ζ ↦ ?_⟩
  rw [hχ, hθψ ζ.property, hψω, Circle.toUnits_apply, Units.val_mk0]

end TauCeti.GlobalNumberFields.HeckeCharacter
