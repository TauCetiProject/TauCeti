/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Twisting elements of a based root pairing with an action

Let `P` be a root pairing with a base `b`, and let a monoid `Γ` act on `P` by automorphisms. A
**twisting element** is a weight `θ` which is fixed by `Γ` and pairs to `1` with every simple
coroot. For the based root datum of a reductive group `G` over a field `k`, with its Galois action,
these are the twisting elements of Buzzard and Gee. They are integral substitutes, defined over
`k`, for the half sum `ρ` of the positive roots: if `G` has a twisting element, then its C-group is
the product of its L-group and `𝔾ₘ`.

The definition does not mention `ρ`, which need not be a weight. If `Γ` preserves the base, then the
sum `2ρ` of the positive roots is fixed by `Γ`, and `θ` is a twisting element exactly when
`2θ - 2ρ` is fixed by `Γ` and killed by every coroot. In particular `ρ` is a twisting element
whenever it is a weight. The weights which are fixed by `Γ` and killed by every coroot act simply
transitively on the twisting elements, if there is one.

## Main definitions

* `RootPairing.Base.IsTwistingElement`: the weight `θ` is fixed by the action and pairs to `1` with
  every simple coroot.
* `RootPairing.Base.twistingElements`: the affine subspace of the twisting elements.

## Main results

* `RootPairing.Base.IsTwistingElement.coroot'_eq_height_flip`: a twisting element pairs with every
  coroot to the height of that coroot, as `ρ` does.
* `RootPairing.Base.isTwistingElement_add_iff_of_mem`: translation by a weight which is fixed by the
  action and killed by every coroot preserves the twisting elements.
* `RootPairing.Base.IsTwistingElement.direction_twistingElements`: if there is a twisting element,
  then the twisting elements are a torsor under the weights which are fixed by the action and killed
  by every coroot. The torsor itself is Mathlib's `AffineSubspace.toAddTorsor`.
* `RootPairing.Base.isTwistingElement_iff_two_smul_sub_twoWeylVector`: if the action preserves the
  base, then `θ` is a twisting element exactly when `2θ - 2ρ` is fixed by the action and killed by
  every coroot.
* `RootPairing.Base.isTwistingElement_iff_two_smul_eq_of_forall_mem_corootKer`: if the action
  preserves the base and only `0` is both fixed by it and killed by every coroot, then `θ` is a
  twisting element exactly when `2θ = 2ρ`. This applies if only `0` is killed by every coroot, as
  for a semisimple group (`RootPairing.Base.isTwistingElement_iff_two_smul_eq`), and if some element
  acts by the opposition automorphism `-w₀`, as for a quasi-split unitary group
  (`RootPairing.Base.isTwistingElement_iff_two_smul_eq_of_eq_oppositionAut`).
* `RootPairing.Base.isTwistingElement_map_iff`: twisting elements are transported by equivalences of
  root pairings.
* `RootPairing.Base.not_isTwistingElement_of_coroot_eq_two_smul`: there is no twisting element if a
  simple coroot is divisible by `2` and `2` is not invertible, as for `PGL₂`.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §5.2 (arXiv:1009.0785).
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Monoid Γ]

/-- A **twisting element** of a based root pairing with an action `μ` of `Γ`: a weight which is
fixed by `Γ` and pairs to `1` with every simple coroot. -/
@[mk_iff]
structure IsTwistingElement (b : P.Base) (μ : Γ →* P.Aut) (θ : M) : Prop where
  /-- A twisting element is fixed by the action. -/
  smul_eq (σ : Γ) : μ σ • θ = θ
  /-- A twisting element pairs to `1` with every simple coroot. -/
  coroot'_eq_one : ∀ i ∈ b.support, P.coroot' i θ = 1

variable {b : P.Base} {μ : Γ →* P.Aut} {θ θ' : M}

/-- For the trivial action, the only condition is on the simple coroots. -/
@[simp]
theorem isTwistingElement_one_iff :
    b.IsTwistingElement (1 : Γ →* P.Aut) θ ↔ ∀ i ∈ b.support, P.coroot' i θ = 1 := by
  rw [isTwistingElement_iff]
  exact and_iff_right fun σ ↦ by rw [_root_.one_apply, one_smul]

/-- If there are no roots, as for a torus, then the twisting elements are the fixed weights. -/
theorem isTwistingElement_iff_of_isEmpty [IsEmpty ι] :
    b.IsTwistingElement μ θ ↔ ∀ σ, μ σ • θ = θ := by
  rw [isTwistingElement_iff]
  exact and_iff_left isEmptyElim

/-! ### Change of the acting monoid and of the root pairing -/

/-- A twisting element for an action is a twisting element for its restrictions. -/
theorem IsTwistingElement.comp {Γ' : Type*} [Monoid Γ'] (h : b.IsTwistingElement μ θ)
    (f : Γ' →* Γ) : b.IsTwistingElement (μ.comp f) θ :=
  ⟨fun σ ↦ h.smul_eq (f σ), h.coroot'_eq_one⟩

/-- Inflating an action along a surjection does not change the twisting elements. -/
theorem isTwistingElement_comp_iff {Γ' : Type*} [Monoid Γ'] {f : Γ' →* Γ}
    (hf : Function.Surjective f) :
    b.IsTwistingElement (μ.comp f) θ ↔ b.IsTwistingElement μ θ :=
  ⟨fun h ↦ ⟨hf.forall.mpr h.smul_eq, h.coroot'_eq_one⟩, fun h ↦ h.comp f⟩

/-- **Twisting elements are transported by equivalences of root pairings.** -/
theorem isTwistingElement_map_iff {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (e : P.Equiv Q) :
    (b.map e).IsTwistingElement (e.autCongr.toMonoidHom.comp μ) (e.weightEquiv θ) ↔
      b.IsTwistingElement μ θ := by
  classical
  refine ⟨fun h ↦ ⟨fun σ ↦ e.weightEquiv.injective ?_, fun i hi ↦ ?_⟩,
    fun h ↦ ⟨fun σ ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have := h.smul_eq σ
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.autCongr_smul] at this
  · rw [← e.coroot'_weightEquiv]
    exact h.coroot'_eq_one _ (support_map_eq b e ▸ Finset.mem_image_of_mem _ hi)
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.autCongr_smul, h.smul_eq]
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (support_map_eq b e ▸ hj)
    rw [e.coroot'_weightEquiv, h.coroot'_eq_one i hi]

/-! ### The torsor of twisting elements -/

section Torsor

variable {G : Type*} [Group G] {ν : G →* P.Aut}

/-- Two twisting elements differ by a weight which is fixed by the action and killed by every
coroot. -/
theorem IsTwistingElement.sub_mem (h : b.IsTwistingElement ν θ) (h' : b.IsTwistingElement ν θ') :
    θ' - θ ∈ (P.weightRepresentation ν).invariants ⊓ P.corootKer := by
  refine ⟨fun σ ↦ ?_, mem_corootKer.mpr <|
    P.coroot'_eq_zero_of_forall_mem_support b fun i hi ↦ ?_⟩
  · rw [weightRepresentation_apply, smul_sub, h.smul_eq, h'.smul_eq]
  · rw [map_sub, h.coroot'_eq_one i hi, h'.coroot'_eq_one i hi, sub_self]

/-- **The twisting elements are the translates of one of them** by the weights which are fixed by
the action and killed by every coroot. -/
theorem IsTwistingElement.isTwistingElement_iff_sub_mem (h : b.IsTwistingElement ν θ) :
    b.IsTwistingElement ν θ' ↔ θ' - θ ∈ (P.weightRepresentation ν).invariants ⊓ P.corootKer := by
  refine ⟨h.sub_mem, fun ⟨hfix, hker⟩ ↦ ?_⟩
  rw [← sub_add_cancel θ' θ]
  refine ⟨fun σ ↦ ?_, fun i hi ↦ ?_⟩
  · rw [smul_add, h.smul_eq, ← weightRepresentation_apply, hfix σ]
  · rw [map_add, mem_corootKer.mp hker i, h.coroot'_eq_one i hi, zero_add]

/-- **Translation by a weight which is fixed by the action and killed by every coroot** preserves
the twisting elements. -/
theorem isTwistingElement_add_iff_of_mem {x : M}
    (hx : x ∈ (P.weightRepresentation ν).invariants ⊓ P.corootKer) :
    b.IsTwistingElement ν (x + θ) ↔ b.IsTwistingElement ν θ :=
  ⟨fun h ↦ h.isTwistingElement_iff_sub_mem.mpr (by simpa using neg_mem hx),
    fun h ↦ h.isTwistingElement_iff_sub_mem.mpr (by simpa using hx)⟩

variable (b ν) in
/-- **The affine subspace of the twisting elements.** If there is a twisting element, its direction
consists of the weights which are fixed by the action and killed by every coroot
(`RootPairing.Base.IsTwistingElement.direction_twistingElements`). -/
def twistingElements : AffineSubspace R M where
  carrier := {θ | b.IsTwistingElement ν θ}
  smul_vsub_vadd_mem' c θ₁ θ₂ θ₃ h₁ h₂ h₃ :=
    h₃.isTwistingElement_iff_sub_mem.mpr <| by
      simpa using Submodule.smul_mem _ c (h₂.sub_mem h₁)

@[simp]
theorem mem_twistingElements : θ ∈ b.twistingElements ν ↔ b.IsTwistingElement ν θ :=
  Iff.rfl

/-- The twisting elements are the translates of one of them, as an equality of affine subspaces. -/
theorem IsTwistingElement.twistingElements_eq_mk' (h : b.IsTwistingElement ν θ) :
    b.twistingElements ν =
      AffineSubspace.mk' θ ((P.weightRepresentation ν).invariants ⊓ P.corootKer) :=
  AffineSubspace.ext fun _ ↦ h.isTwistingElement_iff_sub_mem

/-- **If there is a twisting element, then the twisting elements are a torsor** under the weights
which are fixed by the action and killed by every coroot. -/
theorem IsTwistingElement.direction_twistingElements (h : b.IsTwistingElement ν θ) :
    (b.twistingElements ν).direction = (P.weightRepresentation ν).invariants ⊓ P.corootKer := by
  rw [h.twistingElements_eq_mk', AffineSubspace.direction_mk']

end Torsor

/-! ### Values on the coroots -/

/-- **There is no twisting element if a simple coroot is divisible by `2`** and `2` is not
invertible. For the root datum of `PGL₂` the coroot is twice a generator of the coweights. -/
theorem not_isTwistingElement_of_coroot_eq_two_smul (h2 : ¬ IsUnit (2 : R)) {i : ι}
    (hi : i ∈ b.support) {y : N} (hy : P.coroot i = (2 : R) • y) :
    ¬ b.IsTwistingElement μ θ := fun h ↦ h2 <| by
  have h1 := h.coroot'_eq_one i hi
  rw [coroot', LinearMap.flip_apply, hy, map_smul, smul_eq_mul] at h1
  exact IsUnit.of_mul_eq_one _ h1

section CharZero

variable [CharZero R]

/-- **A twisting element pairs with every coroot to the height of that coroot**, as the half sum of
the positive roots does. -/
theorem IsTwistingElement.coroot'_eq_height_flip (h : b.IsTwistingElement μ θ) (i : ι) :
    P.coroot' i θ = (b.flip.height i : R) := by
  have := b.flip.apply_root_eq_height_zsmul (P.toLinearMap θ) (c := 1) h.coroot'_eq_one i
  rwa [zsmul_one] at this

/-! ### Comparison with the sum of the positive roots -/

variable [Finite ι] [IsDomain R]

/-- **A weight `θ` is a twisting element exactly when `2θ - 2ρ` is fixed by the action and killed by
every coroot**, where `2ρ` is the sum of the positive roots. The action has to preserve the base. If
`θ` is a twisting element, then `2θ - 2ρ` is also fixed by the Weyl group, by
`TauCeti.smul_two_smul_sub_twoWeylVector_of_forall_coroot'_eq_one`. -/
theorem isTwistingElement_iff_two_smul_sub_twoWeylVector (hμ : ∀ σ, μ σ ∈ b.basedAut) :
    b.IsTwistingElement μ θ ↔
      (∀ σ, μ σ • ((2 : R) • θ - twoWeylVector P b) = (2 : R) • θ - twoWeylVector P b) ∧
        (2 : R) • θ - twoWeylVector P b ∈ P.corootKer := by
  have hρ (σ : Γ) : μ σ • twoWeylVector P b = twoWeylVector P b :=
    smul_twoWeylVector_of_mem_basedAut (hμ σ)
  have h2R : IsSMulRegular R (2 : R) := .of_ne_zero two_ne_zero
  -- The weight space is the dual of the coweight space, so it is torsion-free.
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have h2 : IsSMulRegular M (2 : R) := smul_right_injective M two_ne_zero
  have := b.isCrystallographic
  have := b.isReduced
  refine ⟨fun h ↦ ⟨fun σ ↦ ?_, mem_corootKer.mpr <|
    P.coroot'_eq_zero_of_forall_mem_support b fun i hi ↦
      coroot'_two_smul_sub_twoWeylVector_eq_zero P b hi (h.coroot'_eq_one i hi)⟩,
    fun ⟨hfix, hker⟩ ↦ ⟨fun σ ↦ h2 ?_, fun i hi ↦ h2R ?_⟩⟩
  · rw [smul_sub, hρ, smul_comm, h.smul_eq]
  · have := hfix σ
    rwa [smul_sub, hρ, sub_left_inj, smul_comm] at this
  · have := mem_corootKer.mp hker i
    rw [map_sub, map_smul, coroot'_twoWeylVector P b hi, sub_eq_zero] at this
    simpa using this

/-- **If the action preserves the base and the half sum of the positive roots is a weight, then it
is a twisting element.** Here it is given as a weight `θ` with `2θ = 2ρ`. If `2` is invertible, this
applies to `TauCeti.weylVector`, by `TauCeti.two_smul_weylVector`. -/
theorem isTwistingElement_of_two_smul_eq (hμ : ∀ σ, μ σ ∈ b.basedAut)
    (h : (2 : R) • θ = twoWeylVector P b) :
    b.IsTwistingElement μ θ := by
  rw [isTwistingElement_iff_two_smul_sub_twoWeylVector hμ, h, sub_self]
  exact ⟨fun _ ↦ smul_zero _, zero_mem _⟩

/-- **If the action preserves the base and only `0` is both fixed by it and killed by every coroot,
then the only possible twisting element is the half sum of the positive roots.** -/
theorem isTwistingElement_iff_two_smul_eq_of_forall_mem_corootKer (hμ : ∀ σ, μ σ ∈ b.basedAut)
    (h0 : ∀ x ∈ P.corootKer, (∀ σ, μ σ • x = x) → x = 0) :
    b.IsTwistingElement μ θ ↔ (2 : R) • θ = twoWeylVector P b := by
  refine ⟨fun h ↦ ?_, isTwistingElement_of_two_smul_eq hμ⟩
  obtain ⟨hfix, hker⟩ := (isTwistingElement_iff_two_smul_sub_twoWeylVector hμ).mp h
  exact sub_eq_zero.mp (h0 _ hker hfix)

/-- **If the action preserves the base and only `0` is killed by every coroot, then the only
possible twisting element is the half sum of the positive roots.** This is the case of a semisimple
group. -/
theorem isTwistingElement_iff_two_smul_eq (hμ : ∀ σ, μ σ ∈ b.basedAut) (hP : P.corootKer = ⊥) :
    b.IsTwistingElement μ θ ↔ (2 : R) • θ = twoWeylVector P b :=
  isTwistingElement_iff_two_smul_eq_of_forall_mem_corootKer hμ fun _ hx _ ↦
    (Submodule.mem_bot R).mp (hP ▸ hx)

/-- **If the action preserves the base and some element acts by the opposition automorphism `-w₀`,
then the only possible twisting element is the half sum of the positive roots.** This is the case of
a quasi-split unitary group. -/
theorem isTwistingElement_iff_two_smul_eq_of_eq_oppositionAut [P.IsCrystallographic] [P.IsReduced]
    (hμ : ∀ σ, μ σ ∈ b.basedAut) {σ : Γ} (hσ : μ σ = oppositionAut P b) :
    b.IsTwistingElement μ θ ↔ (2 : R) • θ = twoWeylVector P b := by
  refine isTwistingElement_iff_two_smul_eq_of_forall_mem_corootKer hμ fun x hx hfix ↦ ?_
  -- The weight space is the dual of the coweight space, so it is torsion-free.
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  -- The Weyl group fixes `x`, so `-w₀` negates it.
  have h := hfix σ
  rw [hσ, oppositionAut_smul, weylGroup_smul_eq_self_of_mem_corootKer hx, neg_eq_iff_add_eq_zero,
    ← two_smul R x] at h
  exact (smul_eq_zero_iff_right two_ne_zero).mp h

end CharZero

end RootPairing.Base
