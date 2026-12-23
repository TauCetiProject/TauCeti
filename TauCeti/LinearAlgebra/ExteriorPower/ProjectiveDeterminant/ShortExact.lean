/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveShortExact
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration
import TauCeti.RingTheory.Spectrum.Prime.Rank.Exact

/-!
# Determinants of short exact sequences of finite projective modules

Let `0 → M → N → P → 0` be a short exact sequence of modules over a commutative ring `R`, with
maps `f : M → N` and `q : N → P`, where `M` and `P` are finite projective of possibly varying
rank. Then `N` is finite projective, and this file constructs the canonical isomorphism of
determinant lines

`det M ⊗ det P ≃ det N`, `a ⊗ b ↦ f(a) ∧ y`,

where `det` is `TauCeti.projectiveDeterminant`, `f(a)` is the image of `a` in the exterior algebra
of `N`, and `y` is any lift of `b` to the exterior algebra of `N`
(`TauCeti.projectiveDeterminantShortExactEquiv`). The factor of the submodule comes first.

The product `f(a) ∧ y` depends only on the image of `y` in the exterior algebra of `P`: the elements
with image `0` are the sums of products `f(m) ∧ b`, and `f(a) ∧ f(m) ∧ b = f(a ∧ m) ∧ b` vanishes,
since over the locus where `M` has rank `n` the element `a` lies in `⋀ⁿ M` and `⋀ⁿ⁺¹ M = 0`. The
isomorphism is therefore independent of
the splitting `N ≃ M × P` used to construct it from the direct sum
`TauCeti.projectiveDeterminantProdEquiv`. For the same reason it is natural in the sequence and
compatible with base change.

Over modules of constant ranks `n` and `r` the formula is that of
`TauCeti.exteriorPower.shortExactEquivOfProjective`, whose ranks are part of the data
(`TauCeti.projectiveDeterminantShortExactEquiv_ofExteriorPower_tmul`). Here no rank appears, so the
isomorphism can be iterated along a filtration.

## Main definitions

* `TauCeti.projectiveDeterminantShortExactEquiv`: the isomorphism `det M ⊗ det P ≃ det N`.

## Main results

* `TauCeti.exteriorAlgebra_map_mul_eq_of_mem_projectiveDeterminant`: for `a ∈ det M`, the product
  `f(a) ∧ y` depends only on the image of `y` in the exterior algebra of `P`.
* `TauCeti.coe_projectiveDeterminantShortExactEquiv_tmul`: the formula `a ⊗ q(y) ↦ f(a) ∧ y`.
* `TauCeti.projectiveDeterminantShortExactEquiv_ofExteriorPower_tmul`: in constant ranks it is
  `TauCeti.exteriorPower.shortExactEquivOfProjective`.
* `TauCeti.projectiveDeterminantMap_projectiveDeterminantShortExactEquiv`: naturality for maps of
  short exact sequences whose submodules and quotients have equal local ranks;
  `TauCeti.projectiveDeterminantCongr_projectiveDeterminantShortExactEquiv` is the case of
  isomorphisms.
* `TauCeti.projectiveDeterminantShortExactEquiv_baseChange`: compatibility with base change.

## References

* F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves I:
  Preliminaries on "det" and "Div"*, Math. Scand. 39 (1976), Chapter I.
* The Stacks Project, Tag 0FJB (the determinant of an extension).
-/

public section

open scoped TensorProduct

open Module

namespace TauCeti

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

variable {f : M →ₗ[R] N} {q : N →ₗ[R] P}

/-! ### Products with an element of the determinant -/

/-- **Independence of the lift.** If `M → N → P → 0` is exact and `a ∈ det M`, the product
`f(a) ∧ y` depends only on the image of `y` in the exterior algebra of `P`. -/
theorem exteriorAlgebra_map_mul_eq_of_mem_projectiveDeterminant (he : Function.Exact f q)
    (hq : Function.Surjective q) {a : ExteriorAlgebra R M} (ha : a ∈ projectiveDeterminant R M)
    {y y' : ExteriorAlgebra R N} (h : ExteriorAlgebra.map q y = ExteriorAlgebra.map q y') :
    ExteriorAlgebra.map f a * y = ExteriorAlgebra.map f a * y' := by
  classical
  have hz : ExteriorAlgebra.map q (y - y') = 0 := by rw [map_sub, h, sub_self]
  rw [← sub_eq_zero, ← mul_sub]
  generalize y - y' = z at hz ⊢
  -- It suffices to treat the homogeneous components `w` of `z`, which `⋀ⁿ q` maps to zero.
  rw [← DirectSum.sum_support_decompose (fun n ↦ ⋀[R]^n N) z, Finset.mul_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hw : exteriorPower.map n q (DirectSum.decompose (fun n ↦ ⋀[R]^n N) z n) = 0 := by
    refine Subtype.ext ?_
    have := DirectSum.map_decompose_shift (fun n ↦ ⋀[R]^n N) (fun n ↦ ⋀[R]^n P)
      (ExteriorAlgebra.map q : ExteriorAlgebra R N →+ ExteriorAlgebra R P) id Function.injective_id
      (fun _ _ ↦ q.exteriorAlgebra_map_mem_exteriorPower) n z
    simpa [hz] using this
  generalize DirectSum.decompose (fun n ↦ ⋀[R]^n N) z n = w at hw ⊢
  -- The kernel of `⋀ⁿ q` consists of the sums of products `f(m) ∧ b`, and `a ∧ m = 0`.
  rw [← LinearMap.mem_ker, exteriorPower.ker_map_of_surjective hq, he.linearMap_ker_eq] at hw
  obtain rfl | hn := eq_or_ne n 0
  · rw [Submodule.exteriorPowerFiltration_eq_bot_of_lt _ zero_lt_one, Submodule.mem_bot] at hw
    simp [hw]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.2 hn)
    rw [Submodule.exteriorPowerFiltration_range_eq_range] at hw
    obtain ⟨t, rfl⟩ := hw
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add, Submodule.coe_add, mul_add, ht, hu, add_zero]
    | tmul m b =>
      rw [LinearMap.coe_exteriorPowerWedge_tmul, ← mul_assoc, ← map_mul, ← exteriorPower.ι_oneEquiv,
        mul_ι_eq_zero_of_mem_projectiveDeterminant ha, map_zero, zero_mul]

/-! ### The determinant of a short exact sequence -/

section ShortExact

variable [Module.Finite R P] [Module.Projective R P] [Module.Finite R N] [Module.Projective R N]
  (hf : Function.Injective f) (he : Function.Exact f q) (hq : Function.Surjective q)

/-- **The determinant of a short exact sequence** `0 → M → N → P → 0` of finite projective modules:
the isomorphism `det M ⊗ det P ≃ det N` sending `a ⊗ b` to `f(a) ∧ y`, for any lift `y` of `b` to
the exterior algebra of `N` (`TauCeti.coe_projectiveDeterminantShortExactEquiv_tmul`). -/
noncomputable def projectiveDeterminantShortExactEquiv :
    projectiveDeterminant R M ⊗[R] projectiveDeterminant R P ≃ₗ[R] projectiveDeterminant R N :=
  projectiveDeterminantProdEquiv R M P ≪≫ₗ
    (he.exists_linearEquiv_prod_of_projective hf hq).choose.symm.projectiveDeterminantCongr

/-- The determinant isomorphism of a short exact sequence sends `a ⊗ b` to `f(a) ∧ y`, for every
lift `y` of `b` to the exterior algebra of `N`. -/
theorem coe_projectiveDeterminantShortExactEquiv_tmul (a : projectiveDeterminant R M)
    (b : projectiveDeterminant R P) {y : ExteriorAlgebra R N} (hy : ExteriorAlgebra.map q y = b) :
    (projectiveDeterminantShortExactEquiv hf he hq (a ⊗ₜ b) : ExteriorAlgebra R N) =
      ExteriorAlgebra.map f a * y := by
  rw [projectiveDeterminantShortExactEquiv, LinearEquiv.trans_apply]
  simp only [LinearEquiv.coe_projectiveDeterminantCongr_apply,
    coe_projectiveDeterminantProdEquiv_tmul, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map]
  have hs := (he.exists_linearEquiv_prod_of_projective hf hq).choose_spec
  generalize (he.exists_linearEquiv_prod_of_projective hf hq).choose = e at hs ⊢
  obtain ⟨hfe, hqe⟩ := hs
  rw [← hfe]
  refine exteriorAlgebra_map_mul_eq_of_mem_projectiveDeterminant he hq a.property ?_
  -- The inclusion of `P` given by the splitting is a section of `q`.
  have hs : q ∘ₗ (e.symm.toLinearMap ∘ₗ LinearMap.inr R M P) = LinearMap.id := by
    ext x
    simp [hqe]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hs, ExteriorAlgebra.map_id,
    AlgHom.id_apply, hy]

/-- **Constant ranks.** If `M` and `P` have constant ranks `n` and `r`, the determinants are the top
exterior powers, and the determinant isomorphism of a short exact sequence is
`TauCeti.exteriorPower.shortExactEquivOfProjective`. -/
theorem projectiveDeterminantShortExactEquiv_ofExteriorPower_tmul {n r : ℕ}
    (hM : ∀ p, rankAtStalk (R := R) M p = n) (hP : ∀ p, rankAtStalk (R := R) P p = r)
    (a : ⋀[R]^n M) (b : ⋀[R]^r P) :
    projectiveDeterminantShortExactEquiv hf he hq
        (projectiveDeterminantOfExteriorPower n a ⊗ₜ projectiveDeterminantOfExteriorPower r b) =
      projectiveDeterminantOfExteriorPower (n + r)
        (exteriorPower.shortExactEquivOfProjective hf he hq hM hP (a ⊗ₜ b)) := by
  -- Both sides are linear in `a ⊗ b`, so it suffices to compare them on wedges.
  refine LinearMap.congr_fun (M := ⋀[R]^n M ⊗[R] ⋀[R]^r P)
    (f := (projectiveDeterminantShortExactEquiv hf he hq).toLinearMap ∘ₗ TensorProduct.map
      (projectiveDeterminantOfExteriorPower n) (projectiveDeterminantOfExteriorPower r))
    (g := projectiveDeterminantOfExteriorPower (n + r) ∘ₗ
      (exteriorPower.shortExactEquivOfProjective hf he hq hM hP).toLinearMap) ?_ (a ⊗ₜ b)
  refine TensorProduct.ext (_root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦
    _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ Subtype.ext ?_)))
  obtain ⟨z, rfl⟩ := hq.comp_left w
  have hN (p : PrimeSpectrum R) : rankAtStalk (R := R) N p = n + r := by
    rw [he.rankAtStalk_eq_add hf hq, Pi.add_apply, hM, hP]
  have hy : ExteriorAlgebra.map q (ExteriorAlgebra.ιMulti R r z) =
      (projectiveDeterminantOfExteriorPower r (_root_.exteriorPower.ιMulti R r (q ∘ z)) :
        ExteriorAlgebra R P) := by
    simp [rankIdempotent_eq_one_iff.2 hP]
  simp [coe_projectiveDeterminantShortExactEquiv_tmul hf he hq _ _ hy,
    rankIdempotent_eq_one_iff.2 hM, rankIdempotent_eq_one_iff.2 hN,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

section Naturality

variable {M' N' P' : Type*} [AddCommGroup M'] [Module R M'] [Module.Finite R M']
  [Module.Projective R M'] [AddCommGroup N'] [Module R N'] [Module.Finite R N']
  [Module.Projective R N'] [AddCommGroup P'] [Module R P'] [Module.Finite R P']
  [Module.Projective R P'] {f' : M' →ₗ[R] N'} {q' : N' →ₗ[R] P'}
  (hf' : Function.Injective f') (he' : Function.Exact f' q') (hq' : Function.Surjective q')

/-- **Naturality of the determinant of a short exact sequence** for maps `(α, β, γ)` of short exact
sequences whose submodules and quotients have equal local ranks. The middle terms then have equal
local ranks too. -/
theorem projectiveDeterminantMap_projectiveDeterminantShortExactEquiv
    (α : M →ₗ[R] M') (β : N →ₗ[R] N') (γ : P →ₗ[R] P') (hα : β ∘ₗ f = f' ∘ₗ α)
    (hγ : q' ∘ₗ β = γ ∘ₗ q) (hM : rankAtStalk (R := R) M = rankAtStalk M')
    (hP : rankAtStalk (R := R) P = rankAtStalk P')
    (t : projectiveDeterminant R M ⊗[R] projectiveDeterminant R P) :
    β.projectiveDeterminantMap
        (by rw [he.rankAtStalk_eq_add hf hq, he'.rankAtStalk_eq_add hf' hq', hM, hP])
        (projectiveDeterminantShortExactEquiv hf he hq t) =
      projectiveDeterminantShortExactEquiv hf' he' hq'
        (TensorProduct.map (α.projectiveDeterminantMap hM) (γ.projectiveDeterminantMap hP) t) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul a b =>
    obtain ⟨y, hy⟩ := ExteriorAlgebra.map_surjective_iff.2 hq (b : ExteriorAlgebra R P)
    have hy' : ExteriorAlgebra.map q' (ExteriorAlgebra.map β y) =
        (γ.projectiveDeterminantMap hP b : ExteriorAlgebra R P') := by
      -- By `hγ`, applying `q'` after `β` is applying `γ` after `q`, and `q` sends `y` to `b`.
      have h := DFunLike.congr_fun (congrArg ExteriorAlgebra.map hγ) y
      simpa only [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hy,
        ← LinearMap.coe_projectiveDeterminantMap_apply _ hP] using h
    refine Subtype.ext ?_
    rw [TensorProduct.map_tmul, coe_projectiveDeterminantShortExactEquiv_tmul hf' he' hq' _ _ hy']
    simp only [LinearMap.coe_projectiveDeterminantMap_apply,
      coe_projectiveDeterminantShortExactEquiv_tmul hf he hq _ _ hy, map_mul, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hα]

/-- The determinant of a short exact sequence is natural for isomorphisms of short exact sequences.
This is `TauCeti.projectiveDeterminantMap_projectiveDeterminantShortExactEquiv` for isomorphisms
`α`, `β` and `γ`. -/
theorem projectiveDeterminantCongr_projectiveDeterminantShortExactEquiv
    (α : M ≃ₗ[R] M') (β : N ≃ₗ[R] N') (γ : P ≃ₗ[R] P') (hα : β.toLinearMap ∘ₗ f = f' ∘ₗ α)
    (hγ : q' ∘ₗ β = γ.toLinearMap ∘ₗ q)
    (t : projectiveDeterminant R M ⊗[R] projectiveDeterminant R P) :
    β.projectiveDeterminantCongr (projectiveDeterminantShortExactEquiv hf he hq t) =
      projectiveDeterminantShortExactEquiv hf' he' hq'
        (TensorProduct.congr α.projectiveDeterminantCongr γ.projectiveDeterminantCongr t) := by
  simpa only [← LinearEquiv.projectiveDeterminantCongr_toLinearMap, ← TensorProduct.toLinearMap_congr,
    LinearEquiv.coe_toLinearMap] using
    projectiveDeterminantMap_projectiveDeterminantShortExactEquiv hf he hq hf' he' hq' α.toLinearMap
      β.toLinearMap γ.toLinearMap hα hγ (rankAtStalk_eq_of_equiv α) (rankAtStalk_eq_of_equiv γ) t

end Naturality

/-- **Base change of the determinant of a short exact sequence** along an `R`-algebra `A`: under
the identifications `A ⊗ det X ≃ det (A ⊗ X)`, the determinant isomorphism of the base-changed
sequence is the base change of the determinant isomorphism. The base-changed sequence is again short
exact, as `P` is flat and tensoring is right exact. -/
theorem projectiveDeterminantShortExactEquiv_baseChange (A : Type*) [CommRing A] [Algebra R A]
    (a : projectiveDeterminant R M) (b : projectiveDeterminant R P) :
    projectiveDeterminantShortExactEquiv (f := f.baseChange A) (q := q.baseChange A)
        (by simpa only [LinearMap.baseChange_eq_lTensor] using
          LinearMap.lTensor_injective_of_exact_of_flat q hq f hf he A)
        (by simpa only [LinearMap.baseChange_eq_lTensor] using lTensor_exact A he hq)
        (LinearMap.baseChange_surjective A hq)
        (projectiveDeterminantBaseChangeEquiv R M A (1 ⊗ₜ a) ⊗ₜ
          projectiveDeterminantBaseChangeEquiv R P A (1 ⊗ₜ b)) =
      projectiveDeterminantBaseChangeEquiv R N A
        (1 ⊗ₜ projectiveDeterminantShortExactEquiv hf he hq (a ⊗ₜ b)) := by
  obtain ⟨y, hy⟩ := ExteriorAlgebra.map_surjective_iff.2 hq (b : ExteriorAlgebra R P)
  have hy' : ExteriorAlgebra.map (q.baseChange A) (ExteriorAlgebra.baseChangeEquiv R N A (1 ⊗ₜ y)) =
      (projectiveDeterminantBaseChangeEquiv R P A (1 ⊗ₜ b) : ExteriorAlgebra A (A ⊗[R] P)) := by
    simp [ExteriorAlgebra.map_baseChange_baseChangeEquiv, hy]
  refine Subtype.ext ?_
  rw [coe_projectiveDeterminantShortExactEquiv_tmul _ _ _ _ _ hy',
    coe_projectiveDeterminantBaseChangeEquiv_tmul, coe_projectiveDeterminantBaseChangeEquiv_tmul,
    coe_projectiveDeterminantShortExactEquiv_tmul hf he hq _ _ hy,
    ExteriorAlgebra.map_baseChange_baseChangeEquiv, ← map_mul]
  simp

end ShortExact

end TauCeti
