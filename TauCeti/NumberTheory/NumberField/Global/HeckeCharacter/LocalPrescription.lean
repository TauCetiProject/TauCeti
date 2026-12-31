/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Components

import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.RayClass.Chevalley
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.CharacterExtension

/-!
# Hecke characters with prescribed local components

Let `K` be a number field and `S` a finite set of finite places of `K`. Fix a continuous character
`χ_v : K_vˣ → ℂˣ` for each `v ∈ S` and a continuous character `ψ_w : K_wˣ → ℂˣ` for each infinite
place `w`. This file decides when some Hecke character `Ψ` of `K` has components `χ_v` on the whole
of `K_vˣ`, for `v ∈ S`, and `ψ_w` on the whole of `K_wˣ`, for `w ∣ ∞`. Everything is read from the
values

`P(x) = ∏_{v ∈ S} χ_v(x) ∏_{w ∣ ∞} ψ_w(x)`

at the `S`-units `x` of `K`.

* **Bounded ramification.** Such a `Ψ` with conductor exponent at most `n_v` at each `v ∉ S`, where
  the `n_v` are the exponents of a modulus, exists exactly when `P(x) = 1` for every `S`-unit `x`
  with `x ≡ 1` modulo `v ^ n_v` for all `v ∉ S`. In particular a `Ψ` unramified outside `S` exists
  exactly when `P` is trivial on the `S`-units.
* **Arbitrary ramification outside `S`.** Such a `Ψ` exists exactly when every `P(x)` is a root of
  unity.
* **Finite order.** If all `χ_v` and `ψ_w` have finite order, then such a `Ψ` exists and has finite
  order. With `ψ_w = 1` it is trivial at infinity.

Ramification outside `S` cannot be avoided in general: over `ℚ`, with `S = {2}`, `ψ = 1` and
`χ_2(x) = (-1) ^ v_2(x)`, the `S`-unit `2` has `P(2) = -1`, so no `Ψ` is unramified outside `2`.

The prescription also applies after a twist. A Hecke character `Φ` can be changed by a character of
finite order, trivial at infinity, to have prescribed components at `S` that differ from those of
`Φ` by characters of finite order. For a single finite place `v`, every quasi-character of `K_vˣ` is
the component of `ν ‖·‖ ^ s` for some `s : ℂ` and some `ν` of finite order. Several quasi-characters
cannot be prescribed together in this way unless one exponent `s` serves all of them.

## Main results

* `HeckeCharacter.exists_components_eq_and_conductorExponent_le_iff`:
  the criterion with bounded ramification outside `S`.
* `HeckeCharacter.exists_components_eq_and_conductorExponent_eq_zero_iff`:
  the criterion with no ramification outside `S`.
* `HeckeCharacter.exists_components_eq_iff_forall_isOfFinOrder`: the
  criterion with arbitrary ramification outside `S`.
* `HeckeCharacter.exists_isFiniteOrder_components_eq`: characters of
  finite order with prescribed components of finite order.
* `HeckeCharacter.exists_isFiniteOrder_components_mul_eq`: changing the
  components of a given Hecke character at `S` without changing them at infinity.
* `HeckeCharacter.exists_isFiniteOrder_finiteComponent_mul_normPow_eq`:
  the prescription of one arbitrary quasi-character.

## Implementation notes

The product `P` extends to a continuous character of the ideles, and the ideles whose coordinates
outside `S` lie in `U(K_v, n_v)` form an open subgroup, whose principal ideles are the `S`-units
congruent to one. `MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen` then extends `P` from
this subgroup to a character trivial on the principal ideles. If every `P(x)` is a root of unity,
the kernel of `P` on the finitely generated group of `S`-units has finite index, and Chevalley's
theorem `Subgroup.exists_congruenceSubgroup_subgroupOf_le_of_finiteIndex` supplies suitable `n_v`.

The local characters are total families indexed by all finite places; only the values at `S` matter.

## References

* C. Chevalley, *Deux théorèmes d'arithmétique*, J. Math. Soc. Japan **3** (1951), 36–44,
  Théorème 1.
* L. Clozel, M. Harris, R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l Galois
  representations*, Publ. Math. IHÉS **108** (2008), Lemma 4.1.1.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-! ### The product of the prescribed characters -/

section Product

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
  (χ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ →ₜ* ℂˣ)
  (ψ : ∀ w : InfinitePlace K, w.Completionˣ →ₜ* ℂˣ)

/-- The product of the prescribed characters, as a continuous character of the ideles. -/
private def prodLocal : IdeleGroup (𝓞 K) K →ₜ* ℂˣ where
  toFun x := (∏ v ∈ S, χ v (v.ideleFiniteCoord x)) * ∏ w, ψ w (w.ideleInfiniteCoord x)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib, mul_mul_mul_comm]
  continuous_toFun := by
    refine .mul (continuous_finsetProd _ fun v _ ↦ ?_) (continuous_finsetProd _ fun w _ ↦ ?_)
    · exact (χ v).continuous.comp v.continuous_ideleFiniteCoord
    · exact (ψ w).continuous.comp w.continuous_ideleInfiniteCoord

private theorem prodLocal_apply (x : IdeleGroup (𝓞 K) K) :
    prodLocal S χ ψ x =
      (∏ v ∈ S, χ v (v.ideleFiniteCoord x)) * ∏ w, ψ w (w.ideleInfiniteCoord x) := rfl

/-- The ideles whose coordinate at every finite place `v ∉ S` lies in `U(K_v, 𝔪.exponent v)`. -/
private def levelAway (𝔪 : Modulus K) : Subgroup (IdeleGroup (𝓞 K) K) :=
  ⨅ v ∉ S, (unitFiltration (v.adicCompletion K) (𝔪.exponent v)).comap v.ideleFiniteCoord

variable {S}

private theorem mem_levelAway {𝔪 : Modulus K} {x : IdeleGroup (𝓞 K) K} :
    x ∈ levelAway S 𝔪 ↔
      ∀ v ∉ S, v.ideleFiniteCoord x ∈ unitFiltration (v.adicCompletion K) (𝔪.exponent v) := by
  simp [levelAway, Subgroup.mem_iInf]

private theorem isOpen_levelAway (𝔪 : Modulus K) :
    IsOpen (levelAway S 𝔪 : Set (IdeleGroup (𝓞 K) K)) :=
  Subgroup.isOpen_mono (fun _ hx ↦ mem_levelAway.2 fun v _ ↦
    ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx v)
    (isOpen_ideleCongruenceSubgroup 𝔪)

private theorem unitEmbedding_mem_levelAway_iff {𝔪 : Modulus K} {x : Kˣ} :
    IdeleGroup.unitEmbedding (𝓞 K) K x ∈ levelAway S 𝔪 ↔
      x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        ∀ v ∉ S, v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ)) := by
  simp only [mem_levelAway, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff,
    HeightOneSpectrum.valued_ideleFiniteCoord_unitEmbedding_sub_one, forall₂_and,
    ← IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff (R := 𝓞 K),
    Finset.mem_coe]

/-- The product of the prescribed characters at a principal idele. -/
private theorem prodLocal_unitEmbedding (x : Kˣ) :
    prodLocal S χ ψ (IdeleGroup.unitEmbedding (𝓞 K) K x) =
      (∏ v ∈ S, χ v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x)) *
        ∏ w, ψ w (Units.map (algebraMap K w.Completion).toMonoidHom x) := by
  simp only [prodLocal_apply, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
    InfinitePlace.ideleInfiniteCoord_unitEmbedding]

/-- The product of the prescribed characters at an idele concentrated at one finite place. -/
private theorem prodLocal_ofAdicCompletion [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    prodLocal S χ ψ (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) = if v ∈ S then χ v u else 1 := by
  have hne (v') (h : v' ≠ v) :
      χ v' (v'.ideleFiniteCoord (IdeleGroup.ofAdicCompletion (𝓞 K) K v u)) = 1 := by
    rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ h, map_one]
  split_ifs with hv
  · simp [prodLocal_apply, Finset.prod_eq_single_of_mem v hv fun v' _ ↦ hne v']
  · simp [prodLocal_apply, Finset.prod_eq_one fun v' hv' ↦ hne v' (ne_of_mem_of_not_mem hv' hv)]

/-- The product of the prescribed characters at an idele concentrated at one infinite place. -/
private theorem prodLocal_ofCompletion (w : InfinitePlace K) (u : w.Completionˣ) :
    prodLocal S χ ψ (IdeleGroup.ofCompletion (𝓞 K) K w u) = ψ w u := by
  have hne (w') (h : w' ≠ w) :
      ψ w' (w'.ideleInfiniteCoord (IdeleGroup.ofCompletion (𝓞 K) K w u)) = 1 := by
    rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ h, map_one]
  simp [prodLocal_apply, Finset.prod_eq_single_of_mem w (Finset.mem_univ w) fun w' _ ↦ hne w']

private theorem ofAdicCompletion_mem_levelAway {𝔪 : Modulus K} {v : HeightOneSpectrum (𝓞 K)}
    {u : (v.adicCompletion K)ˣ}
    (hu : v ∉ S → u ∈ unitFiltration (v.adicCompletion K) (𝔪.exponent v)) :
    IdeleGroup.ofAdicCompletion (𝓞 K) K v u ∈ levelAway S 𝔪 := by
  refine mem_levelAway.2 fun v' hv' ↦ ?_
  obtain rfl | hne := eq_or_ne v' v
  · simpa using hu hv'
  · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne]
    exact one_mem _

end Product

/-! ### Existence criteria on the `S`-units -/

variable {S : Finset (HeightOneSpectrum (𝓞 K))}
  (χ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ →ₜ* ℂˣ)
  (ψ : ∀ w : InfinitePlace K, w.Completionˣ →ₜ* ℂˣ)

/-- **Prescribed local components with bounded ramification.** There is a Hecke character with
component `χ v` at each `v ∈ S` and `ψ w` at each infinite place `w`, and with conductor exponent at
most `𝔪.exponent v` at each finite place `v ∉ S`, exactly when the product of the prescribed
characters is trivial at every `S`-unit `x` with `x ≡ 1` modulo `v ^ 𝔪.exponent v` for all `v ∉ S`.
Only the exponents of `𝔪` outside `S` enter. -/
theorem exists_components_eq_and_conductorExponent_le_iff (𝔪 : Modulus K) :
    (∃ Ψ : HeckeCharacter K, (∀ v ∈ S, Ψ.finiteComponent v = χ v) ∧
        (∀ w, Ψ.infiniteComponent w = ψ w) ∧ ∀ v ∉ S, Ψ.conductorExponent v ≤ 𝔪.exponent v) ↔
      ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
        (∀ v ∉ S, v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ))) →
          (∏ v ∈ S, χ v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x)) *
            ∏ w, ψ w (Units.map (algebraMap K w.Completion).toMonoidHom x) = 1 := by
  classical
  simp only [← prodLocal_unitEmbedding]
  refine ⟨fun ⟨Ψ, hS, hinf, hcond⟩ x hx hx1 ↦ ?_, fun h ↦ ?_⟩
  · have hmem := mem_levelAway.1 (unitEmbedding_mem_levelAway_iff.2 ⟨hx, hx1⟩)
    rw [prodLocal_apply, Finset.prod_congr rfl fun v hv ↦ by rw [← hS v hv]]
    simp only [← hinf]
    rw [← apply_mk_eq_prod_components Ψ S _ fun v hv ↦
        unitFiltration_antitone (hcond v hv) (hmem v hv),
      IdeleClassGroup.mk_principal ⟨_, x, rfl⟩, map_one]
  · obtain ⟨Θ, hΘ, hres, hN⟩ := (MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen
      (N := IdeleGroup.principalSubgroup (𝓞 K) K)
      ((prodLocal S χ ψ : IdeleGroup (𝓞 K) K →* ℂˣ).domRestrict (levelAway S 𝔪))
      (isOpen_levelAway 𝔪)).2 ⟨
        (prodLocal S χ ψ).continuous.comp continuous_subtypeVal, by
          rintro ⟨_, hx⟩ ⟨x, rfl⟩
          rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, MonoidHom.coe_ofClass]
          exact (unitEmbedding_mem_levelAway_iff.1 hx).elim (h x)⟩
    let Ψ : HeckeCharacter K := ContinuousMonoidHom.quotientLift ⟨Θ, hΘ⟩ _ hN
    have hΨ {x} (hx : x ∈ levelAway S 𝔪) : Ψ (QuotientGroup.mk x) = prodLocal S χ ψ x := by
      have h := DFunLike.congr_fun hres ⟨x, hx⟩
      simp only [MonoidHom.domRestrict_apply, MonoidHom.coe_ofClass] at h
      exact (ContinuousMonoidHom.quotientLift_mk _ _ hN x).trans
        (by rw [ContinuousMonoidHom.coe_mk, h])
    refine ⟨Ψ, fun v hv ↦ ContinuousMonoidHom.ext fun u ↦ ?_,
      fun w ↦ ContinuousMonoidHom.ext fun u ↦ ?_,
      fun v hv ↦ (conductorExponent_le_iff _ _ _).2 fun u hu ↦ ?_⟩
    · rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
        hΨ (ofAdicCompletion_mem_levelAway fun h ↦ (h hv).elim), prodLocal_ofAdicCompletion,
        ite_eq_left hv]
    · rw [infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply,
        hΨ (mem_levelAway.2 fun v _ ↦ by simp), prodLocal_ofCompletion]
    · rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
        hΨ (ofAdicCompletion_mem_levelAway fun _ ↦ hu), prodLocal_ofAdicCompletion, ite_eq_right hv]

/-- **Prescribed local components without further ramification.** There is a Hecke character
unramified outside `S`, with component `χ v` at each `v ∈ S` and `ψ w` at each infinite place `w`,
exactly when the product of the prescribed characters is trivial on the `S`-units. -/
theorem exists_components_eq_and_conductorExponent_eq_zero_iff :
    (∃ Ψ : HeckeCharacter K, (∀ v ∈ S, Ψ.finiteComponent v = χ v) ∧
        (∀ w, Ψ.infiniteComponent w = ψ w) ∧ ∀ v ∉ S, Ψ.conductorExponent v = 0) ↔
      ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
        (∏ v ∈ S, χ v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x)) *
          ∏ w, ψ w (Units.map (algebraMap K w.Completion).toMonoidHom x) = 1 := by
  have h0 (v : HeightOneSpectrum (𝓞 K)) : (Modulus.one K).exponent v = 0 :=
    Modulus.exponent_eq_zero_of_notMem_support (by simp)
  have h := exists_components_eq_and_conductorExponent_le_iff (S := S) χ ψ (Modulus.one K)
  simp only [h0, Nat.le_zero] at h
  refine h.trans (forall₂_congr fun x hx ↦ ⟨fun hx1 ↦ hx1 fun v hv ↦ ?_, fun hx1 _ ↦ hx1⟩)
  have hv1 : v.valuation K (x : K) = 1 := (Set.mem_unit_iff _ _).1 hx v hv
  simpa using (Valuation.map_sub _ _ _).trans (max_le hv1.le (map_one _).le)

/-- The product of the components of a Hecke character at `S` and at infinity takes an `S`-unit to a
root of unity: by the triviality of `Ψ` on `Kˣ` it is the inverse of the product over the ramified
places outside `S`, where the `S`-unit is a local unit. -/
private theorem isOfFinOrder_prod_components (Ψ : HeckeCharacter K) {x : Kˣ}
    (hx : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    IsOfFinOrder
      ((∏ v ∈ S, Ψ.finiteComponent v
          (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x)) *
        ∏ w, Ψ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x)) := by
  classical
  let T : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Filter.eventually_cofinite.1 Ψ.eventually_conductorExponent_eq_zero).toFinset
  have hu (v) (hv : v ∉ S) :
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        unitFiltration (v.adicCompletion K) 0 := by
    rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
    simpa using (Set.mem_unit_iff _ _).1 hx v hv
  have h := apply_mk_eq_prod_components Ψ (S ∪ T \ S)
    (IdeleGroup.unitEmbedding (𝓞 K) K x) fun v hv ↦ by
      have hvST : v ∉ S ∧ Ψ.conductorExponent v = 0 := by simpa [T] using hv
      rw [hvST.2, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
      exact hu v hvST.1
  rw [IdeleClassGroup.mk_principal ⟨_, x, rfl⟩, map_one,
    Finset.prod_union Finset.disjoint_sdiff, mul_right_comm] at h
  simp only [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
    InfinitePlace.ideleInfiniteCoord_unitEmbedding] at h
  rw [eq_inv_of_mul_eq_one_left h.symm]
  refine (CommGroup.mem_torsion _).1 (inv_mem (prod_mem fun v hv ↦ ?_))
  obtain ⟨n, hn, hpow⟩ := exists_ne_zero_forall_pow_eq_one_of_mem_unitFiltration_zero
    (Ψ.finiteComponent v)
  exact (CommGroup.mem_torsion _).2 <| isOfFinOrder_iff_pow_eq_one.2
    ⟨n, Nat.pos_of_ne_zero hn, hpow _ (hu v (Finset.mem_sdiff.1 hv).2)⟩

/-- **The existence criterion for prescribed local components.** There is a Hecke character with
component `χ v` at each `v ∈ S` and `ψ w` at each infinite place `w` exactly when the product of the
prescribed characters takes roots of unity as values on the `S`-units. -/
theorem exists_components_eq_iff_forall_isOfFinOrder :
    (∃ Ψ : HeckeCharacter K, (∀ v ∈ S, Ψ.finiteComponent v = χ v) ∧
        ∀ w, Ψ.infiniteComponent w = ψ w) ↔
      ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
        IsOfFinOrder
          ((∏ v ∈ S, χ v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x)) *
            ∏ w, ψ w (Units.map (algebraMap K w.Completion).toMonoidHom x)) := by
  refine ⟨fun ⟨Ψ, hS, hinf⟩ x hx ↦ ?_, fun h ↦ ?_⟩
  · have hx' := isOfFinOrder_prod_components Ψ hx
    simp only [hinf] at hx'
    rwa [Finset.prod_congr rfl fun v hv ↦ by rw [← hS v hv]]
  · let f : (S : Set (HeightOneSpectrum (𝓞 K))).unit K →* ℂˣ :=
      (prodLocal S χ ψ : IdeleGroup (𝓞 K) K →* ℂˣ).comp
        ((IdeleGroup.unitEmbedding (𝓞 K) K).comp (Subgroup.subtype _))
    have hf_apply (x) : f x =
        (∏ v ∈ S, χ v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x)) *
          ∏ w, ψ w (Units.map (algebraMap K w.Completion).toMonoidHom x) := by
      simp only [f, MonoidHom.comp_apply, MonoidHom.coe_ofClass, Subgroup.subtype_apply,
        prodLocal_unitEmbedding]
    have hf (x) : IsOfFinOrder (f x) := by
      rw [hf_apply]
      exact h x x.property
    have : Finite f.range := CommGroup.finite_of_fg_isMulTorsion _ fun ⟨_, x, hx⟩ ↦
      Submonoid.isOfFinOrder_coe.1 (hx ▸ hf x)
    have : f.ker.FiniteIndex := Subgroup.finiteIndex_ker f
    obtain ⟨𝔪, hinf𝔪, hdisj, hker⟩ :=
      Subgroup.exists_congruenceSubgroup_subgroupOf_le_of_finiteIndex f.ker S
    obtain ⟨Ψ, hS, hinf, -⟩ := (exists_components_eq_and_conductorExponent_le_iff χ ψ 𝔪).2
      fun x hx hx1 ↦ (hf_apply ⟨x, hx⟩).symm.trans <|
        MonoidHom.mem_ker.1 <| hker <| Subgroup.mem_subgroupOf.2 <| mem_congruenceSubgroup.2 <|
          isCongrOne_iff.2 ⟨fun v hv ↦ hx1 v fun hvS ↦
            Finset.disjoint_left.1 hdisj ((𝔪.mem_support_iff v).2 hv) hvS, by simp [hinf𝔪]⟩
    exact ⟨Ψ, hS, hinf⟩

/-! ### Prescribed components of finite order -/

variable {χ ψ}

/-- **Hecke characters of finite order with prescribed components.** If `χ v` has finite order for
every `v ∈ S` and `ψ w` has finite order for every infinite place `w`, then there is a Hecke
character of finite order whose component is `χ v` on the whole of `K_vˣ` for every `v ∈ S`, and
`ψ w` on the whole of `K_wˣ` for every infinite place `w`. It may ramify outside `S`, and its order
may exceed the orders of the prescribed characters. For `ψ = 1` it is trivial at infinity. -/
theorem exists_isFiniteOrder_components_eq (hχ : ∀ v ∈ S, IsOfFinOrder (χ v))
    (hψ : ∀ w, IsOfFinOrder (ψ w)) :
    ∃ Ψ : HeckeCharacter K, Ψ.IsFiniteOrder ∧ (∀ v ∈ S, Ψ.finiteComponent v = χ v) ∧
      ∀ w, Ψ.infiniteComponent w = ψ w := by
  have key {G : Type _} [Group G] [TopologicalSpace G] {f : G →ₜ* ℂˣ} (hf : IsOfFinOrder f)
      (x : G) : f x ∈ CommGroup.torsion ℂˣ :=
    (CommGroup.mem_torsion _).2 <| (MonoidHom.eval x).isOfFinOrder (f.isOfFinOrder_coe.2 hf)
  obtain ⟨Ψ, hS, hinf⟩ := (exists_components_eq_iff_forall_isOfFinOrder χ ψ).2 fun x _ ↦
    (CommGroup.mem_torsion _).1 <|
      mul_mem (prod_mem fun v hv ↦ key (hχ v hv) _) (prod_mem fun w _ ↦ key (hψ w) _)
  exact ⟨Ψ, Ψ.isFiniteOrder_iff_infiniteComponent.2 fun w ↦ hinf w ▸ hψ w, hS, hinf⟩

/-- **Changing finitely many finite components of a Hecke character.** If the prescribed characters
`χ v`, for `v ∈ S`, differ from the components of `Φ` by characters of finite order, then some
product `ν Φ` with `ν` of finite order has component `χ v` at every `v ∈ S` and the same components
as `Φ` at infinity. -/
theorem exists_isFiniteOrder_components_mul_eq (Φ : HeckeCharacter K)
    (hχ : ∀ v ∈ S, IsOfFinOrder (χ v * (Φ.finiteComponent v)⁻¹)) :
    ∃ ν : HeckeCharacter K, ν.IsFiniteOrder ∧ (∀ v ∈ S, (ν * Φ).finiteComponent v = χ v) ∧
      ∀ w, (ν * Φ).infiniteComponent w = Φ.infiniteComponent w := by
  obtain ⟨ν, hν, hS, hinf⟩ := exists_isFiniteOrder_components_eq
    (χ := fun v ↦ χ v * (Φ.finiteComponent v)⁻¹) (ψ := fun _ ↦ 1) hχ fun _ ↦ .one
  exact ⟨ν, hν, fun v hv ↦ by rw [finiteComponent_mul, hS v hv, inv_mul_cancel_right],
    fun w ↦ by
      rw [infiniteComponent_mul, hinf w]
      -- `rw [one_mul]` does not see through the instances on `w.Completion`.
      exact one_mul (Φ.infiniteComponent w)⟩

/-- **Prescribing one arbitrary quasi-character.** At a finite place `v` let `χ v` be any continuous
character of `K_vˣ`, and let `χ u`, for the other `u ∈ S`, and `ψ w`, for `w` infinite, have finite
order. Then there are a Hecke character `ν` of finite order and `s : ℂ` such that `ν ‖·‖ ^ s` has
component `χ v` at `v`, while `ν` itself has component `χ u` at the other `u ∈ S` and `ψ w` at the
infinite places. -/
theorem exists_isFiniteOrder_finiteComponent_mul_normPow_eq (v : HeightOneSpectrum (𝓞 K))
    (hχ : ∀ u ∈ S, u ≠ v → IsOfFinOrder (χ u)) (hψ : ∀ w, IsOfFinOrder (ψ w)) :
    ∃ (ν : HeckeCharacter K) (s : ℂ), ν.IsFiniteOrder ∧
      (ν * normPow K s).finiteComponent v = χ v ∧
      (∀ u ∈ S, u ≠ v → ν.finiteComponent u = χ u) ∧ ∀ w, ν.infiniteComponent w = ψ w := by
  classical
  obtain ⟨s, hs⟩ := exists_isOfFinOrder_mul_normalizedAbsCpowCharacter (χ v)
  obtain ⟨ν, hν, hS, hinf⟩ := exists_isFiniteOrder_components_eq (S := insert v S)
    (χ := Function.update χ v (χ v * normalizedAbsCpowCharacter _ s)) (fun u hu ↦ by
      obtain rfl | hne := eq_or_ne u v
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hne]
        exact hχ u (Finset.mem_of_mem_insert_of_ne hu hne) hne) hψ
  refine ⟨ν, -s, hν, ?_, fun u hu hne ↦ ?_, hinf⟩
  · rw [finiteComponent_mul, hS v (Finset.mem_insert_self v S), Function.update_self,
      finiteComponent_normPow, normalizedAbsCpowCharacter_neg, mul_inv_cancel_right]
  · rw [hS u (Finset.mem_insert_of_mem hu), Function.update_of_ne hne]

end TauCeti.GlobalNumberFields.HeckeCharacter
