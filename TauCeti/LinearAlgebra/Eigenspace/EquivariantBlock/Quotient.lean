/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.LinearAlgebra.Eigenspace.EquivariantBlock.Basic
import TauCeti.RingTheory.Finiteness.Action

/-!
# Blocks of quotient modules

Let `H` be an algebra over a commutative ring `R`, let `V` be an `H`-module, and let
`ρ : A →ₐ[R] Module.End H V` be an action of an `R`-algebra `A` on `V` by `H`-linear endomorphisms.
The algebra `A` also acts on the quotient of `V` by each `H`-submodule that is stable under the
operators `ρ a`. For a left ideal `I` of `H`, the submodule `I • ⊤` is always stable. This file
studies the blocks (`AlgHom.maxGenCharSubmodule`) of these quotients.

The main example has a commutative ring `S` such that `H` is an `S`-algebra and `V` is finitely
generated over `S`. If `J` is an ideal of finite codimension in `S`, then `V ⧸ J V` has finite
dimension, although `V` can have infinite dimension. So the quotient is the direct sum of its blocks
if the operators `ρ a` commute with each other and the base field is algebraically closed. In the
application `V` is a space of automorphic forms, `H` is a Hecke algebra, `S` is the spherical Hecke
algebra at one place, and `A` is the algebra of excursion operators.

## Main definitions

* `AlgHom.mapQ`: the action on the quotient by a stable submodule.
* `AlgHom.quotientSMulTop`: the action on `V ⧸ I • ⊤`, for a left ideal `I` of `H`.

## Main results

* `AlgHom.map_factor_maxGenCharSubmodule_mapQ`: the projection between two quotients maps each block
  onto the block for the same character.
* `AlgHom.maxGenCharSubmodule_quotientSMulTop_pow_ne_bot_iff`: the same characters have a nonzero
  block in `V ⧸ I ^ n • ⊤` and in `V ⧸ I • ⊤`, for `n ≠ 0`.
* `AlgHom.apply_eq_zero_of_mem_of_maxGenCharSubmodule_quotientSMulTop_ne_bot`: if an element of `I`
  acts on `V` as `ρ a`, then a character with a nonzero block in `V ⧸ I • ⊤` is zero at `a`.
* `AlgHom.iSup_maxGenCharSubmodule_quotientSMulTop_eq_top`: the blocks span `V ⧸ J V`, in the main
  example.
* `AlgHom.exists_maxGenCharSubmodule_quotientSMulTop_annihilator_linearMap_ne_zero`: in the main
  example, a quotient of `V` of finite dimension receives a nonzero map from a block of a quotient
  `V ⧸ J V`, and the character gives the eigenvalues.

## References

* C. Xue, *Finiteness of cohomology groups of stacks of shtukas as modules over Hecke algebras, and
  applications*, <https://arxiv.org/abs/1811.09513>, Section 3.6.
-/

public section

open Module End

namespace AlgHom

section Quotient

variable {R H A V : Type*} [CommRing R] [Ring H] [Algebra R H] [Semiring A] [Algebra R A]
  [AddCommGroup V] [Module R V] [Module H V] [IsScalarTower R H V]
  (ρ : A →ₐ[R] Module.End H V)

/-- Let the `H`-submodule `W` of `V` be stable under the operators `ρ a`. The action of `A` on `V`
by `H`-linear endomorphisms induces an action on the quotient `V ⧸ W`. -/
def mapQ (W : Submodule H V) (hW : ∀ a, W ≤ W.comap (ρ a)) : A →ₐ[R] Module.End H (V ⧸ W) where
  toFun a := W.mapQ W (ρ a) (hW a)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
  commutes' r := by ext; simp

variable {ρ} {W : Submodule H V} {hW : ∀ a, W ≤ W.comap (ρ a)}

theorem mapQ_apply (a : A) : ρ.mapQ W hW a = W.mapQ W (ρ a) (hW a) :=
  (rfl)

@[simp]
theorem mapQ_apply_mk (a : A) (v : V) :
    ρ.mapQ W hW a (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ a v) :=
  (rfl)

/-- If the element `z` of `H` acts on `V` as the operator `ρ a`, then this also holds on the
quotient. -/
theorem smul_eq_mapQ_apply {a : A} {z : H} (hz : ∀ v : V, z • v = ρ a v) (x : V ⧸ W) :
    z • x = ρ.mapQ W hW a x := by
  induction x using Submodule.Quotient.induction_on with | _ v
  rw [mapQ_apply_mk, ← hz, Submodule.Quotient.mk_smul]

/-- Commuting operators induce commuting operators on the quotient. -/
theorem commute_mapQ {a b : A} (h : Commute (ρ a) (ρ b)) :
    Commute (ρ.mapQ W hW a) (ρ.mapQ W hW b) := by
  ext v
  simpa using congrArg W.mkQ (LinearMap.congr_fun h.eq v)

/-- The projections between the quotients of `V` by two stable submodules commute with the actions
of `A`. -/
theorem factor_mapQ_apply {W' : Submodule H V} {hW' : ∀ a, W' ≤ W'.comap (ρ a)} (h : W ≤ W') (a : A)
    (x : V ⧸ W) :
    Submodule.factor h (ρ.mapQ W hW a x) = ρ.mapQ W' hW' a (Submodule.factor h x) := by
  induction x using Submodule.Quotient.induction_on with | _ v
  simp [Submodule.factor]

variable (ρ) in
/-- The action of `A` on `V ⧸ I • ⊤`, for a left ideal `I` of `H`. The submodule `I • ⊤` is stable
under each `H`-linear endomorphism of `V`. -/
abbrev quotientSMulTop (I : Ideal H) : A →ₐ[R] Module.End H (V ⧸ I • (⊤ : Submodule H V)) :=
  ρ.mapQ _ fun a ↦ Submodule.smul_top_le_comap_smul_top I (ρ a)

section Domain

variable [IsDomain R]

/-- Let the element `z` of the left ideal `I` act on `V` as the operator `ρ a`. Then `χ a = 0` for
each `χ` with a nonzero block in `V ⧸ I • ⊤`. -/
theorem apply_eq_zero_of_mem_of_maxGenCharSubmodule_quotientSMulTop_ne_bot {I : Ideal H}
    [IsTorsionFree R (V ⧸ I • (⊤ : Submodule H V))] {χ : A → R}
    (hχ : (ρ.quotientSMulTop I).maxGenCharSubmodule χ ≠ ⊥) {a : A} {z : H} (hzI : z ∈ I)
    (hz : ∀ v : V, z • v = ρ a v) : χ a = 0 := by
  refine apply_eq_zero_of_maxGenCharSubmodule_ne_bot _ hχ ?_
  ext v
  simpa [← hz, -Submodule.Quotient.mk_smul] using
    Submodule.smul_mem_smul hzI (Submodule.mem_top (x := v))

/-- Let `W ≤ W'` be stable submodules of `V`. If the blocks for the characters of `A` span `V ⧸ W`,
then each of them maps onto the block of `V ⧸ W'`. -/
theorem map_factor_maxGenCharSubmodule_mapQ {W' : Submodule H V} {hW' : ∀ a, W' ≤ W'.comap (ρ a)}
    [IsTorsionFree R (V ⧸ W')] (h : W ≤ W')
    (hspan : ⨆ χ : A →ₐ[R] R, (ρ.mapQ W hW).maxGenCharSubmodule χ = ⊤) (χ : A →ₐ[R] R) :
    ((ρ.mapQ W hW).maxGenCharSubmodule χ).map (Submodule.factor h) =
      (ρ.mapQ W' hW').maxGenCharSubmodule χ :=
  map_maxGenCharSubmodule_of_surjective (Submodule.factor_surjective h) (factor_mapQ_apply h) hspan
    χ

/-- **Nilpotent ideals do not change the characters.** Let a power of the left ideal `I` of `H` kill
`V`, and let the blocks for the characters of `A` span `V`. Let `φ : V →ₗ[H] V'` be a surjective map
that commutes with the actions of `A`, with kernel in `I • ⊤`. Then a character has a nonzero block
in `V` if and only if it has a nonzero block in `V'`. -/
theorem maxGenCharSubmodule_ne_bot_iff_of_ker_le_smul_top {V' : Type*} [AddCommGroup V']
    [Module R V'] [Module H V'] [IsScalarTower R H V'] [IsTorsionFree R V] [IsTorsionFree R V']
    {σ : A →ₐ[R] Module.End H V'} {φ : V →ₗ[H] V'} (hsurj : Function.Surjective φ)
    (hφ : ∀ a v, φ (ρ a v) = σ a (φ v)) (hspan : ⨆ χ : A →ₐ[R] R, ρ.maxGenCharSubmodule χ = ⊤)
    {I : Ideal H} {n : ℕ} (hn : I ^ n • (⊤ : Submodule H V) = ⊥)
    (hker : LinearMap.ker φ ≤ I • ⊤) (χ : A →ₐ[R] R) :
    ρ.maxGenCharSubmodule χ ≠ ⊥ ↔ σ.maxGenCharSubmodule χ ≠ ⊥ := by
  rw [← map_maxGenCharSubmodule_of_surjective hsurj hφ hspan χ, not_iff_not]
  refine ⟨fun h ↦ by rw [h, Submodule.map_bot], fun h ↦ ?_⟩
  set B : (A →ₐ[R] R) → Submodule H V := fun χ ↦ ρ.maxGenCharSubmodule χ
  have hB (ψ) : I • B ψ ≤ B ψ := Submodule.smul_le_right
  -- The block lies in `I • ⊤`, which is the sum of the submodules `I • B ψ` of the blocks `B ψ`.
  have hle : B χ ≤ I • B χ ⊔ ⨆ (ψ) (_ : ψ ≠ χ), I • B ψ := by
    rw [← iSup_split_single (fun ψ ↦ I • B ψ) χ, ← Submodule.smul_iSup, hspan]
    exact (LinearMap.le_ker_iff_map.mpr h).trans hker
  -- The blocks are independent, so the block for `χ` is `I • B χ`.
  have hdisj : Disjoint (B χ) (⨆ (ψ) (_ : ψ ≠ χ), I • B ψ) :=
    (ρ.iSupIndep_maxGenCharSubmodule χ).mono_right (iSup₂_mono fun ψ _ ↦ hB ψ)
  have hI : I • B χ = B χ :=
    eq_of_le_of_inf_le_of_le_sup (hB χ) (hdisj.le_bot.trans bot_le) hle
  have hpow (k : ℕ) : I ^ k • B χ = B χ := by
    induction k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ k ih => rw [Submodule.pow_succ, Submodule.mul_smul, hI, ih]
  exact le_bot_iff.mp <| (hpow n).ge.trans <| (smul_mono_right _ le_top).trans_eq hn

/-- Let `n` be nonzero, and let the blocks for the characters of `A` span `V ⧸ I ^ n • ⊤`. Then a
character has a nonzero block in `V ⧸ I ^ n • ⊤` if and only if it has one in `V ⧸ I • ⊤`. The
blocks themselves can be different. -/
theorem maxGenCharSubmodule_quotientSMulTop_pow_ne_bot_iff {I : Ideal H} {n : ℕ} (hn : n ≠ 0)
    [IsTorsionFree R (V ⧸ I ^ n • (⊤ : Submodule H V))]
    [IsTorsionFree R (V ⧸ I • (⊤ : Submodule H V))]
    (hspan : ⨆ χ : A →ₐ[R] R, (ρ.quotientSMulTop (I ^ n)).maxGenCharSubmodule χ = ⊤)
    (χ : A →ₐ[R] R) :
    (ρ.quotientSMulTop (I ^ n)).maxGenCharSubmodule χ ≠ ⊥ ↔
      (ρ.quotientSMulTop I).maxGenCharSubmodule χ ≠ ⊥ := by
  have hle : I ^ n • (⊤ : Submodule H V) ≤ I • ⊤ := Submodule.smul_mono_left (Ideal.pow_le_self hn)
  have hmap (J : Ideal H) : J • (⊤ : Submodule H (V ⧸ I ^ n • (⊤ : Submodule H V))) =
      (J • ⊤ : Submodule H V).map (Submodule.mkQ _) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  refine maxGenCharSubmodule_ne_bot_iff_of_ker_le_smul_top (Submodule.factor_surjective hle)
    (factor_mapQ_apply hle) hspan (n := n) (I := I) ?_ ?_ χ
  · rw [hmap, Submodule.mkQ_map_self]
  · rw [hmap, Submodule.factor, Submodule.mapQ, Submodule.ker_liftQ]
    simp

end Domain

end Quotient

section IsAlgClosed

variable {K S H A V M : Type*} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S] [Ring H]
  [Algebra K H] [Algebra S H] [Semiring A] [Algebra K A] [AddCommGroup V] [Module K V] [Module S V]
  [Module H V] [IsScalarTower K S V] [IsScalarTower K H V] [IsScalarTower S H V] [Module.Finite S V]
  {ρ : A →ₐ[K] Module.End H V}

/-- Let `V` be finitely generated over the commutative ring `S`, let `J` be an ideal of finite
codimension in `S`, and let the operators `ρ a` commute with each other. Over an algebraically
closed field, the blocks for the characters of `A` span `V ⧸ J V`. -/
theorem iSup_maxGenCharSubmodule_quotientSMulTop_eq_top (hρ : ∀ a b, Commute (ρ a) (ρ b))
    (J : Ideal S) [Module.Finite K (S ⧸ J)] :
    ⨆ χ : A →ₐ[K] K, (ρ.quotientSMulTop (J.map (algebraMap S H))).maxGenCharSubmodule χ = ⊤ :=
  have := finite_quotient_map_algebraMap_smul_top (R := K) (H := H) (M := V) J
  iSup_maxGenCharSubmodule_eq_top_of_isAlgClosed _ fun a b ↦ commute_mapQ (hρ a b)

/-- **Quotients of finite dimension have a character.** Let `V` be finitely generated over the
commutative ring `S`, and let the operators `ρ a` commute with each other. Let `g : V →ₗ[H] M` be a
nonzero map to an `H`-module of finite dimension over the algebraically closed field `K`, and let
`J` be the annihilator of `M` in `S`. There is a character `χ` of `A` such that `M` receives a
nonzero map from the block of `V ⧸ J V` for `χ`. If an element of `H` acts on `V` as `ρ a` and on
`M` as a scalar, then the scalar is `χ a`. -/
theorem exists_maxGenCharSubmodule_quotientSMulTop_annihilator_linearMap_ne_zero
    (hρ : ∀ a b, Commute (ρ a) (ρ b)) [AddCommGroup M] [Module K M] [Module S M] [Module H M]
    [IsScalarTower K S M] [IsScalarTower K H M] [IsScalarTower S H M] [Module.Finite K M]
    {g : V →ₗ[H] M} (hg : g ≠ 0) :
    ∃ χ : A →ₐ[K] K,
      (∃ h : (ρ.quotientSMulTop ((annihilator S M).map (algebraMap S H))).maxGenCharSubmodule χ
        →ₗ[H] M, h ≠ 0) ∧
      ∀ {a : A} {z : H} {μ : K}, (∀ v : V, z • v = ρ a v) → (∀ m : M, z • m = μ • m) → χ a = μ := by
  have : IsNoetherian K (S ⧸ annihilator S M) := isNoetherian_quotient_annihilator K S M
  have hI : (annihilator S M).map (algebraMap S H) ≤ annihilator H M :=
    Ideal.map_le_iff_le_comap.mpr fun s hs ↦ mem_annihilator.mpr fun m ↦
      (algebraMap_smul H s m).trans (mem_annihilator.mp hs m)
  have hker : (annihilator S M).map (algebraMap S H) • (⊤ : Submodule H V) ≤ LinearMap.ker g :=
    Submodule.smul_le.mpr fun z hz v _ ↦ by
      rw [LinearMap.mem_ker, map_smul, mem_annihilator.mp (hI hz)]
  have hg' : Submodule.liftQ _ g hker ≠ 0 := fun h ↦ hg <| by
    rw [← Submodule.liftQ_mkQ _ g hker, h, LinearMap.zero_comp]
  obtain ⟨χ, hχ⟩ := exists_domRestrict_maxGenCharSubmodule_ne_zero
    (iSup_maxGenCharSubmodule_quotientSMulTop_eq_top hρ (annihilator S M)) hg'
  exact ⟨χ, ⟨_, hχ⟩, fun hV hM ↦
    apply_eq_of_domRestrict_maxGenCharSubmodule_ne_zero hχ (smul_eq_mapQ_apply hV) hM⟩

end IsAlgClosed

end AlgHom
