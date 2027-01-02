/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
public import TauCeti.Algebra.Module.Torsion.Map
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RingTheory.Length

/-!
# The kernel–cokernel exact sequence of multiplication by a scalar

Let `r` be an element of a commutative ring `R`. Multiplication by `r` is an endomorphism of every
`R`-module `M`; its kernel is the `r`-torsion `M[r] = Submodule.torsionBy R M r` and its cokernel
is `M ⧸ rM = QuotSMulTop r M`. For a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `R`-modules the
snake lemma, applied to multiplication by `r` on the three terms, gives the six-term exact sequence

`0 → M₁[r] → M₂[r] → M₃[r] → M₁ ⧸ rM₁ → M₂ ⧸ rM₂ → M₃ ⧸ rM₃ → 0`.

The functor `QuotSMulTop r` and the right-exact half of this sequence are Mathlib's
(`QuotSMulTop.map`, `QuotSMulTop.map_exact`, `QuotSMulTop.map_surjective`); the torsion functor
`TauCeti.torsionByMap` and the left-exact half are in `TauCeti.Algebra.Module.Torsion.Map`. This
file supplies the connecting map `TauCeti.torsionByδ` (Mathlib's `SnakeLemma.δ'` for this diagram),
exactness at its two ends, and its naturality in morphisms of short exact sequences.

Naturality is what makes the connecting map compatible with extra structure. For `R = ℤ`, `r = ℓ`
and a group `G` acting on the sequence by additive automorphisms, each `g : G` gives a morphism of
the sequence to itself, and `TauCeti.torsionByδ_comp_torsionByMap` says that the connecting map
commutes with the actions of `g` on `M₃[ℓ]` and on `M₁ ⧸ ℓM₁`. This is the form in which the
sequence enters the comparison of `M ⧸ ℓM` with `M[ℓ]` for `G`-modules in Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, (7.3.3).

For `R = ℤ` and an injective additive map `f : Λ → E`, the sequence `0 → Λ → E → E / f(Λ) → 0`
with the orbit space `E / f(Λ)` of translation by the range of `f` is short exact; for a lattice
`Λ` in a real vector space `E` this is the torus `E / Λ`. Its connecting map
`LinearMap.orbitRelQuotientTorsionByδ` sends an `r`-torsion point `[β]` with `r • β = f l` to the
class of `l` in `Λ ⧸ rΛ`, so this class does not depend on the representative `β`.

## Main definitions

* `TauCeti.torsionByδ`: the connecting map `M₃[r] →ₗ[R] M₁ ⧸ rM₁` of a short exact sequence.
* `TauCeti.torsionByδLinearMap`: `TauCeti.torsionByδ` promoted to an `R ⧸ (r)`-linear map.
* `TauCeti.torsionByδEquiv`: the connecting map as an isomorphism, when multiplication by `r` is
  bijective on `M₂`.
* `LinearMap.orbitRelQuotientTorsionByδ`: the connecting map `(E / f(Λ))[r] → Λ ⧸ rΛ` of the orbit
  space of an injective map `f : Λ → E`.
* `LinearMap.orbitRelQuotientTorsionByδEquiv`: the connecting map of an orbit space as an
  isomorphism, when multiplication by `r` is bijective on `E`.

## Main results

* `TauCeti.torsionByδ_eq`: the connecting map sends `g y` to the class of `z` when `f z = r • y`.
  Conversely, `x` goes to the class of `z` only if there is such a `y` above `x`
  (`TauCeti.torsionByδ_eq_mk_iff`).
* `TauCeti.torsionByδ_apply_eq_factor_of_eq_smul`: multiplication by `m` from `M₃[mk]` to `M₃[k]`
  corresponds to reduction from `M₁ ⧸ mkM₁` to `M₁ ⧸ kM₁`.
* `TauCeti.exact_torsionByMap_torsionByδ`, `TauCeti.exact_torsionByδ_quotSMulTop_map`: exactness
  at `M₃[r]` and at `M₁ ⧸ rM₁`.
* `TauCeti.injective_torsionByδ`, `TauCeti.surjective_torsionByδ`: the connecting map is injective
  (resp. surjective) when multiplication by `r` is injective (resp. surjective) on `M₂`.
* `TauCeti.torsionByδ_comp_torsionByMap`: naturality of the connecting map.
* `TauCeti.length_torsionBy_add_length_torsionBy_add_length_quotSMulTop_eq`: the sums of the
  lengths of alternate terms of the six-term sequence are equal (both possibly infinite).
* `TauCeti.rank_torsionBy_add_rank_torsionBy_add_rank_quotSMulTop_eq`: the same for the ranks over a
  ring of scalars with the rank–nullity property, such as a commutative domain.
* `TauCeti.finite_quotSMulTop_of_exact`: `M₁ ⧸ rM₁` is finite when `M₃[r]` and `M₂ ⧸ rM₂` are.
* `LinearMap.orbitRelQuotientTorsionByδ_eq`, `LinearMap.quotSMulTop_mk_eq_mk_of_smul_eq`: the
  connecting map of an orbit space sends `[β]` to the class of `l` when `r • β = f l`, and this
  class is independent of the representative `β`.
* `LinearMap.injective_orbitRelQuotientTorsionByδ`: the connecting map of an orbit space is
  injective when multiplication by `r` is injective on `E`.
* `LinearMap.orbitRelQuotientTorsionByδEquiv_symm_mk`: the inverse of the connecting isomorphism
  of an orbit space sends the class of `l` to the class of `β` when `r • β = f l`.
* `LinearMap.orbitRelQuotientTorsionByδ_torsionByMap`: naturality of the connecting map of orbit
  spaces in maps of the lattices and of the ambient groups.
-/

public section

open Function Submodule

open scoped Pointwise

namespace TauCeti

section Snake

universe u

variable {R : Type*} [CommRing R] (r : R) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- `M ⧸ rM` is the cokernel of multiplication by `r`. -/
theorem exact_toLinearMap_mkQ (M : Type*) [AddCommGroup M] [Module R M] :
    Exact (DistribSMul.toLinearMap R M r) (r • (⊤ : Submodule R M)).mkQ := by
  rw [LinearMap.exact_iff, ker_mkQ, pointwise_smul_def, Submodule.map_top]

variable {r} {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

variable (r) in
/-- **The connecting map** `M₃[r] → M₁ ⧸ rM₁` of a short exact sequence `0 → M₁ → M₂ → M₃ → 0`:
Mathlib's snake-lemma map `SnakeLemma.δ'` for multiplication by `r` on the three terms. It is
characterized by `TauCeti.torsionByδ_eq`: lift `x` to `y ∈ M₂`, write `r • y = f z`, and take the
class of `z`. -/
noncomputable def torsionByδ (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    torsionBy R M₃ r →ₗ[R] QuotSMulTop r M₁ :=
  SnakeLemma.δ' (DistribSMul.toLinearMap R M₁ r) (DistribSMul.toLinearMap R M₂ r)
    (DistribSMul.toLinearMap R M₃ r) f g hfg f g hfg (LinearMap.ext fun x ↦ map_smul f r x)
    (LinearMap.ext fun x ↦ map_smul g r x) (torsionBy R M₃ r).subtype (exact_subtype_torsionBy r M₃)
    (r • (⊤ : Submodule R M₁)).mkQ (exact_toLinearMap_mkQ r M₁) hg hf

/-- **The characterization of the connecting map**: if `g y = x` and `f z = r • y`, then the
connecting map sends `x` to the class of `z`. -/
theorem torsionByδ_eq (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (x : torsionBy R M₃ r) {y : M₂} (hy : g y = x) {z : M₁} (hz : f z = r • y) :
    torsionByδ r hfg hf hg x = Submodule.Quotient.mk z :=
  SnakeLemma.δ'_eq _ _ _ _ _ hfg _ _ hfg _ _ _ _ _ _ hg hf x y hy z hz

/-- **The value of the connecting map.** The connecting map sends `x ∈ M₃[r]` to the class of
`z ∈ M₁` exactly when `x` has a preimage `y` in `M₂` with `r y = f z`. -/
theorem torsionByδ_eq_mk_iff (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    {x : torsionBy R M₃ r} {z : M₁} :
    torsionByδ r hfg hf hg x = Submodule.Quotient.mk z ↔ ∃ y, g y = x ∧ f z = r • y := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, hz⟩ ↦ torsionByδ_eq hfg hf hg x hy hz⟩
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z', hz'⟩ := (hfg (r • y)).1 <| by
    rw [map_smul, hy]
    exact (mem_torsionBy_iff _ _).1 x.property
  -- `z` and `z'` differ by some `r w`, so replace `y` by `y + f w`
  rw [torsionByδ_eq hfg hf hg x hy hz', eq_comm, Submodule.Quotient.eq,
    mem_smul_pointwise_iff_exists] at h
  obtain ⟨w, -, hw⟩ := h
  have hfw := congrArg f hw
  rw [map_sub, map_smul, hz'] at hfw
  exact ⟨y + f w, by rw [map_add, hy, hfg.apply_apply_eq_zero, add_zero],
    by rw [smul_add, hfw, add_sub_cancel]⟩

/-- **Multiplication by `m` is reduction of classes**: if `x` is killed by `m * k` and `y = m • x`,
the connecting map at level `k` sends `y` to the reduction modulo `k` of the image of `x` at level
`m * k`. For `R = ℤ`, `m = ℓ` and `k = ℓ ^ (s - 1)` these are the transition maps of an `ℓ`-adic
Tate module. -/
theorem torsionByδ_apply_eq_factor_of_eq_smul (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) {m k : R} (x : torsionBy R M₃ (m * k)) (y : torsionBy R M₃ k)
    (hy : (y : M₃) = m • (x : M₃)) :
    torsionByδ k hfg hf hg y =
      Submodule.factor (by rw [mul_smul]; exact Submodule.smul_le_self_of_tower m _)
        (torsionByδ (m * k) hfg hf hg x) := by
  -- lift `x` to `w ∈ M₂` with `(m * k) • w = f z`; then `m • w` lifts `y` and `k • (m • w) = f z`
  obtain ⟨w, hw⟩ := hg x
  obtain ⟨z, hz⟩ := (hfg ((m * k) • w)).1 <| by
    rw [map_smul, hw]
    exact (mem_torsionBy_iff _ _).1 x.property
  rw [torsionByδ_eq hfg hf hg x hw hz, ← Submodule.mkQ_apply, Submodule.factor_mk,
    Submodule.mkQ_apply]
  exact torsionByδ_eq hfg hf hg y (by rw [map_smul, hw, hy]) (by rw [hz, mul_comm, mul_smul])

/-- **Exactness at `M₃[r]`**: the kernel of the connecting map is the image of `M₂[r]`. -/
theorem exact_torsionByMap_torsionByδ (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) : Exact (torsionByMap r g) (torsionByδ r hfg hf hg) :=
  SnakeLemma.exact_δ'_right _ _ _ _ _ hfg _ _ hfg _ _ _ (exact_subtype_torsionBy r M₂) _ _ _ _ hg
    hf _ (subtype_comp_torsionByMap r g).symm (torsionBy R M₃ r).injective_subtype

/-- **Exactness at `M₁ ⧸ rM₁`**: the kernel of `M₁ ⧸ rM₁ → M₂ ⧸ rM₂` is the image of the
connecting map. -/
theorem exact_torsionByδ_quotSMulTop_map (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) :
    Exact (torsionByδ r hfg hf hg) (QuotSMulTop.map r f) :=
  SnakeLemma.exact_δ'_left _ _ _ _ _ hfg _ _ hfg _ _ _ _ _ _ _ (exact_toLinearMap_mkQ r M₂) hg hf
    _ (QuotSMulTop.map_comp_mkQ r f) (r • (⊤ : Submodule R M₁)).mkQ_surjective

/-- **Finiteness of `M₁ ⧸ rM₁` along an exact sequence** `0 → M₁ → M₂ → M₃`: if `M₃[r]` and
`M₂ ⧸ rM₂` are finite, so is `M₁ ⧸ rM₁`, which sits between them in the six-term sequence. The map
`g` need not be surjective: the sequence is read as a short exact sequence ending in the image of
`g`. -/
theorem finite_quotSMulTop_of_exact (hfg : Exact f g) (hf : Injective f)
    [Finite (torsionBy R M₃ r)] [Finite (QuotSMulTop r M₂)] : Finite (QuotSMulTop r M₁) := by
  have hfg' := hfg.rangeRestrict
  have : Finite (torsionBy R (LinearMap.range g) r) := Finite.of_injective _
    (injective_torsionByMap (r := r) (LinearMap.range g).injective_subtype)
  let := Fintype.ofFinite (torsionBy R (LinearMap.range g) r)
  let := Fintype.ofFinite (QuotSMulTop r M₂)
  have h := exact_torsionByδ_quotSMulTop_map (r := r) hfg' hf g.surjective_rangeRestrict
  exact (AddGroup.fintypeOfKerLeRange
    (torsionByδ r hfg' hf g.surjective_rangeRestrict).toAddMonoidHom
    (QuotSMulTop.map r f).toAddMonoidHom fun x hx ↦ (h x).1 hx).finite

/-- **Injectivity of the connecting map**: when multiplication by `r` is injective on `M₂`, the
connecting map `M₃[r] → M₁ ⧸ rM₁` is injective, since its kernel is the image of `M₂[r] = 0`. -/
theorem injective_torsionByδ (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hr : Injective fun x : M₂ ↦ r • x) : Injective (torsionByδ r hfg hf hg) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    -- `x` comes from `M₂[r]`, which vanishes.
    obtain ⟨y, rfl⟩ := (exact_torsionByMap_torsionByδ hfg hf hg x).1 hx
    have hy : y = 0 := Subtype.ext (hr (by simp))
    rw [hy, map_zero]

/-- **Surjectivity of the connecting map**: when multiplication by `r` is surjective on `M₂`, the
connecting map `M₃[r] → M₁ ⧸ rM₁` is surjective, since `M₂ ⧸ rM₂` vanishes. -/
theorem surjective_torsionByδ (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hr : Surjective fun x : M₂ ↦ r • x) : Surjective (torsionByδ r hfg hf hg) :=
  fun q ↦ (exact_torsionByδ_quotSMulTop_map hfg hf hg q).1 <| by
    -- `M₂ ⧸ rM₂` vanishes, so `q` maps to zero.
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨w, hw⟩ := hr (f z)
    rw [QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero, ← hw]
    exact Submodule.smul_mem_pointwise_smul w r ⊤ trivial

/-- **Lengths along the six-term sequence**: for a short exact sequence `0 → M₁ → M₂ → M₃ → 0`,
`ℓ(M₁[r]) + ℓ(M₃[r]) + ℓ(M₂ ⧸ rM₂) = ℓ(M₂[r]) + ℓ(M₁ ⧸ rM₁) + ℓ(M₃ ⧸ rM₃)`. No finiteness is
assumed: both sides may be infinite. When all six lengths are finite, this says that
`ℓ(M ⧸ rM) - ℓ(M[r])` is additive in short exact sequences. -/
theorem length_torsionBy_add_length_torsionBy_add_length_quotSMulTop_eq (hfg : Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    Module.length R (torsionBy R M₁ r) + Module.length R (torsionBy R M₃ r) +
        Module.length R (QuotSMulTop r M₂) =
      Module.length R (torsionBy R M₂ r) + Module.length R (QuotSMulTop r M₁) +
        Module.length R (QuotSMulTop r M₃) :=
  length_add_length_add_length_eq_of_cyclic_exact (δ₁ := 0) (exact_torsionByMap hfg hf)
    (exact_torsionByMap_torsionByδ hfg hf hg) (exact_torsionByδ_quotSMulTop_map hfg hf hg)
    (QuotSMulTop.map_exact r hfg hg)
    ((LinearMap.exact_zero_iff_surjective _ _).2 (QuotSMulTop.map_surjective r hg))
    ((LinearMap.exact_zero_iff_injective _ _).2 (injective_torsionByMap hf))

/-- **Ranks along the six-term sequence**: for a short exact sequence `0 → M₁ → M₂ → M₃ → 0`,
`rank(M₁[r]) + rank(M₃[r]) + rank(M₂ ⧸ rM₂) = rank(M₂[r]) + rank(M₁ ⧸ rM₁) + rank(M₃ ⧸ rM₃)`. The
ranks are taken over any ring `A` of scalars with the rank–nullity property, for instance a
commutative domain `A` with an `A`-algebra `R`, and may be infinite. When they are finite, this says
that `rank(M ⧸ rM) - rank(M[r])` is additive in short exact sequences. -/
theorem rank_torsionBy_add_rank_torsionBy_add_rank_quotSMulTop_eq (A : Type*) [Ring A] [SMul A R]
    [HasRankNullity.{u} A] {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁] [Module A M₁]
    [IsScalarTower A R M₁] [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower A R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module A M₃] [IsScalarTower A R M₃] {f : M₁ →ₗ[R] M₂}
    {g : M₂ →ₗ[R] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Module.rank A (torsionBy R M₁ r) + Module.rank A (torsionBy R M₃ r) +
        Module.rank A (QuotSMulTop r M₂) =
      Module.rank A (torsionBy R M₂ r) + Module.rank A (QuotSMulTop r M₁) +
        Module.rank A (QuotSMulTop r M₃) := by
  -- At each middle term, the rank is the sum of the ranks of the images of the two adjacent maps.
  have key {P Q T : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
      [AddCommGroup T] [Module A T] {a : P →ₗ[A] Q} {b : Q →ₗ[A] T} (h : Exact a b) :
      Module.rank A Q = Module.rank A (LinearMap.range b) + Module.rank A (LinearMap.range a) := by
    rw [← h.linearMap_ker_eq, b.rank_range_add_rank_ker]
  have h₂ := key (a := (torsionByMap r f).restrictScalars A)
    (b := (torsionByMap r g).restrictScalars A) (exact_torsionByMap hfg hf)
  have h₃ := key (a := (torsionByMap r g).restrictScalars A)
    (b := (torsionByδ r hfg hf hg).restrictScalars A) (exact_torsionByMap_torsionByδ hfg hf hg)
  have h₄ := key (a := (torsionByδ r hfg hf hg).restrictScalars A)
    (b := (QuotSMulTop.map r f).restrictScalars A) (exact_torsionByδ_quotSMulTop_map hfg hf hg)
  have h₅ := key (a := (QuotSMulTop.map r f).restrictScalars A)
    (b := (QuotSMulTop.map r g).restrictScalars A) (QuotSMulTop.map_exact r hfg hg)
  rw [rank_range_of_injective ((torsionByMap r f).restrictScalars A)
    (injective_torsionByMap hf)] at h₂
  rw [rank_range_of_surjective ((QuotSMulTop.map r g).restrictScalars A)
    (QuotSMulTop.map_surjective r hg)] at h₅
  rw [h₂, h₃, h₄, h₅]
  ac_rfl

variable (r) in
/-- **The connecting isomorphism `M₃[r] ≃ M₁ ⧸ rM₁`.** When multiplication by `r` is bijective on
`M₂`, both `M₂[r]` and `M₂ ⧸ rM₂` vanish, so the six-term sequence makes the connecting map an
isomorphism. For `R = ℤ`, `r ≠ 0` and a lattice `M₁` in a real vector space `M₂` with quotient
torus `M₃`, this identifies the `r`-torsion points of the torus with `M₁ ⧸ rM₁`. -/
noncomputable def torsionByδEquiv (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hr : Bijective fun x : M₂ ↦ r • x) : torsionBy R M₃ r ≃ₗ[R] QuotSMulTop r M₁ :=
  LinearEquiv.ofBijective (torsionByδ r hfg hf hg)
    ⟨injective_torsionByδ hfg hf hg hr.1, surjective_torsionByδ hfg hf hg hr.2⟩

/-- The connecting isomorphism is the connecting map. -/
@[simp]
theorem torsionByδEquiv_apply (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hr : Bijective fun x : M₂ ↦ r • x) (x : torsionBy R M₃ r) :
    torsionByδEquiv r hfg hf hg hr x = torsionByδ r hfg hf hg x :=
  (rfl)

variable {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃] {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}

/-- **Naturality of the connecting map**: a morphism `(α, β, γ)` of short exact sequences
intertwines the two connecting maps, `δ' ∘ γ[r] = (α mod r) ∘ δ`. -/
theorem torsionByδ_comp_torsionByMap (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hfg' : Exact f' g') (hf' : Injective f') (hg' : Surjective g') {α : M₁ →ₗ[R] N₁}
    {β : M₂ →ₗ[R] N₂} {γ : M₃ →ₗ[R] N₃} (hαβ : β ∘ₗ f = f' ∘ₗ α) (hβγ : γ ∘ₗ g = g' ∘ₗ β) :
    torsionByδ r hfg' hf' hg' ∘ₗ torsionByMap r γ =
      QuotSMulTop.map r α ∘ₗ torsionByδ r hfg hf hg := by
  ext x
  -- lift `x` to `y ∈ M₂`; then `g (r • y) = r • x = 0`, so `r • y = f z` for some `z ∈ M₁`
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z, hz⟩ := (hfg (r • y)).1 <| by
    rw [map_smul, hy]
    exact (mem_torsionBy_iff _ _).1 x.property
  have hy' : g' (β y) = torsionByMap r γ x := by
    simpa [hy] using (LinearMap.congr_fun hβγ y).symm
  have hz' : f' (α z) = r • β y := by
    simpa [hz] using (LinearMap.congr_fun hαβ z).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, torsionByδ_eq hfg' hf' hg' _ hy' hz',
    torsionByδ_eq hfg hf hg x hy hz, QuotSMulTop.map_apply_mk]

end Snake

section QuotientLinear

variable {R : Type*} [CommRing R] (r : R) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

variable {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

/-- `TauCeti.torsionByδ` promoted to an `R ⧸ (r)`-linear connecting map
`M₃[r] →ₗ[R ⧸ (r)] M₁ ⧸ rM₁`. -/
noncomputable def torsionByδLinearMap (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    torsionBy R M₃ r →ₗ[R ⧸ Ideal.span {r}] QuotSMulTop r M₁ :=
  LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (torsionByδ r hfg hf hg)

@[simp]
theorem coe_torsionByδLinearMap (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    ⇑(torsionByδLinearMap r hfg hf hg) = ⇑(torsionByδ r hfg hf hg) := (rfl)

end QuotientLinear

end TauCeti

/-! ### Orbit spaces of injective maps -/

namespace LinearMap

open TauCeti

variable {Λ E : Type*} [AddCommGroup Λ] [AddCommGroup E] (f : Λ →ₗ[ℤ] E) (hf : Injective f)
  (r : ℤ)

/-- **The connecting map of an orbit space** `(E / f(Λ))[r] → Λ ⧸ rΛ`, for an injective additive
map `f : Λ → E` and the orbit space `E / f(Λ)` of translation by its range, for instance a lattice
and its torus: the connecting map `TauCeti.torsionByδ` of the exact sequence
`0 → Λ → E → E / f(Λ) → 0`. It sends the class of `β` with `r • β = f l` to the class of `l`
(`LinearMap.orbitRelQuotientTorsionByδ_eq`). -/
noncomputable def orbitRelQuotientTorsionByδ :
    torsionBy ℤ (AddAction.orbitRel.Quotient (range f) E) r →ₗ[ℤ] QuotSMulTop r Λ :=
  torsionByδ r (g := (range f).orbitRelQuotientMkHom.toIntLinearMap)
    (exact_orbitRelQuotientMkHom_range f) hf (range f).orbitRelQuotientMkHom_surjective

/-- **The characterization of the connecting map of an orbit space**: if `x` is the class of `β`
and `r • β = f l`, then `x` is sent to the class of `l`. -/
theorem orbitRelQuotientTorsionByδ_eq (x : torsionBy ℤ (AddAction.orbitRel.Quotient (range f) E) r)
    {β : E} (hx : (x : AddAction.orbitRel.Quotient (range f) E) = Quotient.mk _ β) {l : Λ}
    (hl : f l = r • β) :
    f.orbitRelQuotientTorsionByδ hf r x = Submodule.Quotient.mk l :=
  torsionByδ_eq _ hf _ x (by simpa using hx.symm) hl

/-- The class of `β` in the orbit space `E / f(Λ)` is `r`-torsion if and only if `r • β` lies in
the range of `f`. -/
theorem mk_mem_torsionBy_orbitRelQuotient_iff {β : E} :
    (Quotient.mk _ β : AddAction.orbitRel.Quotient (range f) E) ∈ torsionBy ℤ _ r ↔
      ∃ l, f l = r • β := by
  have h := map_zsmul (range f).orbitRelQuotientMkHom r β
  rw [Submodule.coe_orbitRelQuotientMkHom] at h
  rw [mem_torsionBy_iff, ← h, Submodule.orbitRelQuotient_mk_eq_zero_iff, mem_range]

/-- The connecting map of an orbit space is injective when multiplication by `r` is injective on
`E`, as for a real vector space and `r ≠ 0`. -/
theorem injective_orbitRelQuotientTorsionByδ (hr : Injective fun v : E ↦ r • v) :
    Injective (f.orbitRelQuotientTorsionByδ hf r) :=
  injective_torsionByδ _ hf _ hr

/-- **The connecting isomorphism of an orbit space** `(E / f(Λ))[r] ≃ Λ ⧸ rΛ`, when
multiplication by `r` is bijective on `E`: for a lattice `Λ` in a real vector space `E` and
`r ≠ 0`, the `r`-torsion points of the torus `E / Λ` are the lattice modulo `r`. -/
noncomputable def orbitRelQuotientTorsionByδEquiv (hr : Bijective fun v : E ↦ r • v) :
    torsionBy ℤ (AddAction.orbitRel.Quotient (range f) E) r ≃ₗ[ℤ] QuotSMulTop r Λ :=
  torsionByδEquiv r (g := (range f).orbitRelQuotientMkHom.toIntLinearMap)
    (exact_orbitRelQuotientMkHom_range f) hf (range f).orbitRelQuotientMkHom_surjective hr

/-- The connecting isomorphism of an orbit space is the connecting map. -/
@[simp]
theorem orbitRelQuotientTorsionByδEquiv_apply (hr : Bijective fun v : E ↦ r • v)
    (x : torsionBy ℤ (AddAction.orbitRel.Quotient (range f) E) r) :
    f.orbitRelQuotientTorsionByδEquiv hf r hr x = f.orbitRelQuotientTorsionByδ hf r x :=
  (rfl)

/-- The inverse of the connecting isomorphism of an orbit space sends the class of `l` to the
class of any `β` with `r • β = f l`. -/
theorem orbitRelQuotientTorsionByδEquiv_symm_mk (hr : Bijective fun v : E ↦ r • v) {l : Λ}
    {β : E} (hl : f l = r • β) :
    ((f.orbitRelQuotientTorsionByδEquiv hf r hr).symm (Submodule.Quotient.mk l) :
        AddAction.orbitRel.Quotient (range f) E) = Quotient.mk _ β := by
  have hx := (f.mk_mem_torsionBy_orbitRelQuotient_iff r).2 ⟨l, hl⟩
  have h : (f.orbitRelQuotientTorsionByδEquiv hf r hr).symm (Submodule.Quotient.mk l) =
      ⟨_, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq, orbitRelQuotientTorsionByδEquiv_apply,
      f.orbitRelQuotientTorsionByδ_eq hf r ⟨_, hx⟩ rfl hl]
  rw [h]

/-- **Naturality of the connecting map of orbit spaces.** Let `f : Λ → E` and `f' : Λ' → E'` be
injective, and let `φ : E → E'` and `ψ : Λ → Λ'` be additive with `φ ∘ f = f' ∘ ψ`, so that `φ`
induces an additive map `E / f(Λ) → E' / f'(Λ')` of orbit spaces. On `r`-torsion, this map
corresponds to `ψ` modulo `r`. -/
theorem orbitRelQuotientTorsionByδ_torsionByMap {Λ' E' : Type*} [AddCommGroup Λ'] [AddCommGroup E']
    {f' : Λ' →ₗ[ℤ] E'} (hf' : Injective f') {φ : E →ₗ[ℤ] E'} {ψ : Λ →ₗ[ℤ] Λ'}
    (h : ∀ l, φ (f l) = f' (ψ l)) (x : torsionBy ℤ (AddAction.orbitRel.Quotient (range f) E) r) :
    f'.orbitRelQuotientTorsionByδ hf' r (torsionByMap r ((range f).orbitRelQuotientMap (range f') φ
        (range_le_comap_range_of_comp_eq (LinearMap.ext h))).toIntLinearMap x) =
      QuotSMulTop.map r ψ (f.orbitRelQuotientTorsionByδ hf r x) :=
  LinearMap.congr_fun (torsionByδ_comp_torsionByMap (r := r) (exact_orbitRelQuotientMkHom_range f)
    hf (range f).orbitRelQuotientMkHom_surjective (exact_orbitRelQuotientMkHom_range f') hf'
    (range f').orbitRelQuotientMkHom_surjective (α := ψ) (β := φ) (LinearMap.ext h)
    (LinearMap.ext fun e ↦ by simp)) x

include hf in
/-- **Independence of the lift.** If `β₁` and `β₂` represent the same point of the orbit space
`E / f(Λ)`, and `r • β₁ = f l₁`, `r • β₂ = f l₂`, then `l₁` and `l₂` agree modulo `rΛ`. -/
theorem quotSMulTop_mk_eq_mk_of_smul_eq {β₁ β₂ : E}
    (hβ : (Quotient.mk _ β₁ : AddAction.orbitRel.Quotient (range f) E) = Quotient.mk _ β₂)
    {l₁ l₂ : Λ} (hl₁ : f l₁ = r • β₁) (hl₂ : f l₂ = r • β₂) :
    (Submodule.Quotient.mk l₁ : QuotSMulTop r Λ) = Submodule.Quotient.mk l₂ := by
  have hx := (f.mk_mem_torsionBy_orbitRelQuotient_iff r).2 ⟨l₁, hl₁⟩
  rw [← f.orbitRelQuotientTorsionByδ_eq hf r ⟨_, hx⟩ rfl hl₁,
    f.orbitRelQuotientTorsionByδ_eq hf r ⟨_, hx⟩ hβ hl₂]

end LinearMap
