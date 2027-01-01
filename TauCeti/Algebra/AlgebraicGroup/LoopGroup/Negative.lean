/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LieAlgebra
public import TauCeti.RingTheory.LaurentSeries.PrincipalPart
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Quasiregular
import TauCeti.Algebra.Coalgebra.Convolution.Ideal

/-!
# The strictly negative loop group

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`. This file
defines the strictly negative loop group `L⁻⁻G(R)`, the group of loops `g` over `R` such that the
values of `g - 1` lie in `t⁻¹R[t⁻¹]`, and compares it with the group `L⁺G(R)` of positive loops. The
two groups meet only in the identity, and every loop over `R` that is positive modulo an ideal of
square zero is a strictly negative loop times a positive loop. So `L⁻⁻G` describes the first-order
deformations of the base point of `LG/L⁺G`. All this holds for every affine group `G`, smooth or
not.

For `G = GL_n` and loops given as matrices, this group is
`TauCeti.LaurentSeries.negativeLoopSubgroup`, which the lattice description of the affine
Grassmannian uses.

The factorization is explicit. Let `I` be the ideal and `g` the loop, let `g₋` be the part of `g`
with negative exponents, and let `δ` be the part with negative exponents of the convolution product
`g₋ * g⁻¹`. On the series that are positive modulo `I`, taking the part with negative exponents is a
derivation modulo `I⟦t⟧`, so `δ` is a tangent vector with values in `I⸨t⸩`. The strictly
negative loop is `1 + δ`.

## Main definitions

* `TauCeti.HopfAlgebra.negativeLoopSubgroup k H R`: the subgroup `L⁻⁻G(R)` of `G(R⸨t⸩)`.

## Main results

* `TauCeti.HopfAlgebra.negativeLoopSubgroup_le_comap_mapValue`,
  `TauCeti.HopfAlgebra.loopGroup_map_mem_negativeLoopSubgroup`,
  `TauCeti.HopfAlgebra.negativeLoopSubgroup_le_comap_mapDomain`: naturality in `R` and in `G`.
* `TauCeti.HopfAlgebra.mem_negativeLoopSubgroup_iff_of_adjoin_eq_top`: strict negativity can be
  checked on generators of `H`.
* `TauCeti.HopfAlgebra.mapDomain_mem_negativeLoopSubgroup_iff`: strict negativity can be checked in
  a group containing `G` as a closed subgroup.
* `TauCeti.HopfAlgebra.exists_mem_negativeLoopSubgroup_mapDomain_eq`: a strictly negative loop of a
  group containing `G` as a closed subgroup comes from `L⁻⁻G` if its inverse satisfies the equations
  of `G`.
* `TauCeti.HopfAlgebra.eq_one_of_mem_negativeLoopSubgroup_of_mem_range_positiveLoopToLoop`:
  `L⁻⁻G(R) ∩ L⁺G(R) = 1`.
* `TauCeti.HopfAlgebra.exists_mem_negativeLoopSubgroup_inv_mul_mem_range`: the factorization
  of loops that are positive modulo an ideal of square zero.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer_mem_negativeLoopSubgroup_iff`: the Lie
  algebra of `L⁻⁻G` consists of the tangent vectors with values in `t⁻¹R[t⁻¹]`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §2.3, in
  particular Lemma 2.3.5, where the group is denoted `L^{<0}G`.
-/

public section

open CategoryTheory Coalgebra TrivSqZeroExt WithConv
open scoped LaurentSeries DualNumber TensorProduct

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

open _root_.TauCeti.LaurentSeries

section Loops

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]
  {R : Type w} [CommRing R] [Algebra k R]

/-- The convolution product of linear maps that differ from the unit by maps with values in
principal parts differs from the unit by a map with values in principal parts. -/
private theorem mul_sub_one_mem_principalPartSubmodule {f g : WithConv (H →ₗ[k] R⸨X⸩)}
    (hf : ∀ h, (f - 1).ofConv h ∈ principalPartSubmodule k R 0)
    (hg : ∀ h, (g - 1).ofConv h ∈ principalPartSubmodule k R 0) (h : H) :
    (f * g - 1).ofConv h ∈ principalPartSubmodule k R 0 := by
  have hmul : principalPartSubmodule k R 0 * principalPartSubmodule k R 0 ≤
      principalPartSubmodule k R 0 := Submodule.mul_le.2 fun a ha b hb ↦
    principalPartSubmodule_monotone (by norm_num : (0 + 0 - 1 : ℤ) ≤ 0)
      (mul_mem_principalPartSubmodule ha hb)
  rw [mul_sub_one_eq_add_add_mul, ofConv_add, ofConv_add, LinearMap.add_apply, LinearMap.add_apply]
  exact add_mem (add_mem (hf h) (hg h)) (hmul (LinearMap.convMul_apply_mem_mul hf hg h))

/-- The values of `g - 1` in the convolution algebra. -/
private theorem toConv_toLinearMap_sub_one_apply (g : WithConv (H →ₐ[k] R⸨X⸩)) (h : H) :
    (toConv g.ofConv.toLinearMap - 1).ofConv h =
      g.ofConv h - algebraMap k R⸨X⸩ (counit h) := by
  simp

variable (k H R) in
/-- The **strictly negative loop group** `L⁻⁻G(R)`: the loops whose values differ from those of the
identity by principal parts, series in `t⁻¹R[t⁻¹]`. These are the points of `G` over `R[t⁻¹]` that
specialize to the identity at `t = ∞`. -/
def negativeLoopSubgroup : Subgroup (WithConv (H →ₐ[k] R⸨X⸩)) where
  carrier := {g | ∀ h, g.ofConv h - algebraMap k R⸨X⸩ (counit h) ∈ principalPartSubmodule k R 0}
  mul_mem' {f g} hf hg h := by
    simp only [Set.mem_ofPred_eq, ← toConv_toLinearMap_sub_one_apply] at hf hg ⊢
    rw [AlgHom.toLinearMap_convMul]
    exact mul_sub_one_mem_principalPartSubmodule hf hg h
  one_mem' h := by simp
  inv_mem' {g} hg h := by simpa using hg (HopfAlgebra.antipode k h)

/-- A loop is strictly negative exactly when its values differ from those of the identity by
principal parts. -/
theorem mem_negativeLoopSubgroup_iff {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ negativeLoopSubgroup k H R ↔
      ∀ h, g.ofConv h - algebraMap k R⸨X⸩ (counit h) ∈ principalPartSubmodule k R 0 :=
  Iff.rfl

/-- Strict negativity can be checked on generators of the coordinate algebra. -/
theorem mem_negativeLoopSubgroup_iff_of_adjoin_eq_top {s : Set H} (hs : Algebra.adjoin k s = ⊤)
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    g ∈ negativeLoopSubgroup k H R ↔
      ∀ h ∈ s, g.ofConv h - algebraMap k R⸨X⸩ (counit h) ∈ principalPartSubmodule k R 0 := by
  refine ⟨fun hg h _ ↦ mem_negativeLoopSubgroup_iff.1 hg h, fun hg ↦
    mem_negativeLoopSubgroup_iff.2 fun h ↦ ?_⟩
  induction hs ▸ Algebra.mem_top (R := k) (x := h) using Algebra.adjoin_induction with
  | mem h hh => exact hg h hh
  | algebraMap r => simp
  | add a b _ _ ha hb => simpa only [map_add, add_sub_add_comm] using add_mem ha hb
  | mul a b _ _ ha hb =>
    have hmul := principalPartSubmodule_monotone (by norm_num : (0 + 0 - 1 : ℤ) ≤ 0)
      (mul_mem_principalPartSubmodule ha hb)
    have hab : g.ofConv (a * b) - algebraMap k R⸨X⸩ (counit (a * b)) =
        (g.ofConv a - algebraMap k R⸨X⸩ (counit a)) *
            (g.ofConv b - algebraMap k R⸨X⸩ (counit b)) +
          (counit (R := k) b • (g.ofConv a - algebraMap k R⸨X⸩ (counit a)) +
            counit (R := k) a • (g.ofConv b - algebraMap k R⸨X⸩ (counit b))) := by
      simp only [map_mul, Bialgebra.counit_mul, Algebra.smul_def]
      ring
    rw [hab]
    exact add_mem hmul (add_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb))

variable {S : Type*} [CommRing S] [Algebra k S]

/-- A change of coefficients `f : R →ₐ[k] S` maps `L⁻⁻G(R)` to `L⁻⁻G(S)`. -/
theorem negativeLoopSubgroup_le_comap_mapValue (f : R →ₐ[k] S) :
    negativeLoopSubgroup k H R ≤
      (negativeLoopSubgroup k H S).comap (AlgHom.mapValue (HahnSeries.mapAlgHom f)) := by
  refine fun g hg ↦ Subgroup.mem_comap.2 (mem_negativeLoopSubgroup_iff.2 fun h ↦ ?_)
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    ← AlgHom.commutes (HahnSeries.mapAlgHom f), ← map_sub,
    ← RingHom.coe_coe (HahnSeries.mapAlgHom f), HahnSeries.coe_mapAlgHom]
  exact mapRingHom_mem_principalPartSubmodule (f : R →+* S)
    (mem_negativeLoopSubgroup_iff.1 hg h)

/-- A map of coefficient algebras sends strictly negative loops to strictly negative loops. This is
`negativeLoopSubgroup_le_comap_mapValue` for the loop group functor. -/
theorem loopGroup_map_mem_negativeLoopSubgroup {A B : CommAlgCat.{w} k} (f : A ⟶ B)
    {g : (loopGroup k H).obj A} (hg : g ∈ negativeLoopSubgroup k H A) :
    (loopGroup k H).map f g ∈ negativeLoopSubgroup k H B := by
  rw [loopGroup_map_apply]
  exact negativeLoopSubgroup_le_comap_mapValue f.hom hg

/-- **Strict negativity descends along jointly injective families.** If the maps `f i : R → S i` are
jointly injective, a loop over `R` is strictly negative as soon as its images over all `S i` are. -/
theorem mem_negativeLoopSubgroup_of_forall_mapValue {ι : Type*} {S : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] (f : ∀ i, R →ₐ[k] S i)
    (hf : ∀ r : R, (∀ i, f i r = 0) → r = 0) {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ i, AlgHom.mapValue (HahnSeries.mapAlgHom (f i)) g ∈ negativeLoopSubgroup k H (S i)) :
    g ∈ negativeLoopSubgroup k H R := by
  refine mem_negativeLoopSubgroup_iff.2 fun h ↦
    mem_principalPartSubmodule_iff.2 fun n hn ↦ hf _ fun i ↦ ?_
  have := coeff_eq_zero_of_mem_principalPartSubmodule
    (mem_negativeLoopSubgroup_iff.1 (hg i) h) hn
  rwa [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    ← AlgHom.commutes (HahnSeries.mapAlgHom (f i)), ← map_sub, HahnSeries.coeff_mapAlgHom] at this

/-- A homomorphism of affine groups, given by `φ : H' →ₐc[k] H`, maps strictly negative loops to
strictly negative loops. -/
theorem negativeLoopSubgroup_le_comap_mapDomain {H' : Type*} [Semiring H']
    [_root_.HopfAlgebra k H'] (φ : H' →ₐc[k] H) :
    negativeLoopSubgroup k H R ≤ (negativeLoopSubgroup k H' R).comap (BialgHom.mapDomain φ) := by
  refine fun g hg ↦ Subgroup.mem_comap.2 (mem_negativeLoopSubgroup_iff.2 fun h ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, ← CoalgHomClass.counit_comp_apply φ h]
  exact mem_negativeLoopSubgroup_iff.1 hg (φ h)

/-- If `φ : H' →ₐc[k] H` is surjective, so that it presents a closed subgroup `G` of `G'`, a loop of
`G` is strictly negative exactly when it is strictly negative as a loop of `G'`. -/
theorem mapDomain_mem_negativeLoopSubgroup_iff {H' : Type*} [Semiring H']
    [_root_.HopfAlgebra k H'] {φ : H' →ₐc[k] H} (hφ : Function.Surjective φ)
    {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    BialgHom.mapDomain φ g ∈ negativeLoopSubgroup k H' R ↔ g ∈ negativeLoopSubgroup k H R := by
  refine ⟨fun hg ↦ mem_negativeLoopSubgroup_iff.2 (hφ.forall.2 fun h ↦ ?_),
    fun hg ↦ negativeLoopSubgroup_le_comap_mapDomain φ hg⟩
  have h1 := mem_negativeLoopSubgroup_iff.1 hg h
  rwa [BialgHom.mapDomain_apply_apply, ← CoalgHomClass.counit_comp_apply φ h] at h1

/-- **Strictly negative loops of a closed subgroup.** Let the surjection `φ : H' →ₐc[k] H` present a
closed subgroup `G` of `G'`. If `n` is a strictly negative loop of `G'` such that `n⁻¹` vanishes on
the kernel of `φ`, then `n` is the image of a strictly negative loop of `G`. -/
theorem exists_mem_negativeLoopSubgroup_mapDomain_eq {H' : Type*} [Semiring H']
    [_root_.HopfAlgebra k H'] {φ : H' →ₐc[k] H} (hφ : Function.Surjective φ)
    {n : WithConv (H' →ₐ[k] R⸨X⸩)} (hn : n ∈ negativeLoopSubgroup k H' R)
    (h : ∀ f, φ f = 0 → n⁻¹.ofConv f = 0) :
    ∃ m ∈ negativeLoopSubgroup k H R, BialgHom.mapDomain φ m = n := by
  -- `n⁻¹` is constant on the fibres of `φ`, so it descends to `H`.
  have hfib (a b : H') (hab : φ a = φ b) : n⁻¹.ofConv a = n⁻¹.ofConv b := by
    have h0 := h (a + (-1 : k) • b) (by simpa [hab] using (add_smul (1 : k) (-1) (φ b)).symm)
    rwa [map_add, map_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  let m : H →ₐ[k] R⸨X⸩ := AlgHom.descend (φ : H' →ₐ[k] H) hφ n⁻¹.ofConv hfib
  have hm : BialgHom.mapDomain φ (toConv m) = n⁻¹ := ofConv_injective <| AlgHom.ext fun x ↦
    (BialgHom.mapDomain_apply_apply _ _ _).trans (AlgHom.descend_apply ..)
  refine ⟨(toConv m)⁻¹, inv_mem ((mapDomain_mem_negativeLoopSubgroup_iff hφ).1 ?_), ?_⟩
  · rw [hm]
    exact inv_mem hn
  · rw [map_inv, hm, inv_inv]

/-- **`L⁻⁻G` and `L⁺G` intersect trivially**: a loop that is strictly negative and positive is the
identity. -/
theorem eq_one_of_mem_negativeLoopSubgroup_of_mem_range_positiveLoopToLoop
    {R : CommAlgCat.{w} k} {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : g ∈ negativeLoopSubgroup k H R)
    (hg' : g ∈ ((positiveLoopToLoop k H).app R).hom.range) : g = 1 := by
  refine ofConv_injective (AlgHom.ext fun h ↦ sub_eq_zero.1 ?_)
  rw [AlgHom.convOne_apply]
  refine Submodule.disjoint_def.1 (disjoint_lattice_principalPartSubmodule (R := k) 0) _
    (mem_lattice_iff.2 fun n hn ↦ ?_) (mem_negativeLoopSubgroup_iff.1 hg h)
  rw [HahnSeries.coeff_sub, mem_range_positiveLoopToLoop_app_iff.1 hg' h n hn,
    HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne, sub_zero]

/-- Strictly negative loops with the same class modulo `L⁺G(R)` are equal: the map
`L⁻⁻G(R) → LG(R)/L⁺G(R)` is injective. -/
theorem inv_mul_mem_range_positiveLoopToLoop_iff_of_mem_negativeLoopSubgroup
    {R : CommAlgCat.{w} k} {g g' : WithConv (H →ₐ[k] R⸨X⸩)} (hg : g ∈ negativeLoopSubgroup k H R)
    (hg' : g' ∈ negativeLoopSubgroup k H R) :
    g⁻¹ * g' ∈ ((positiveLoopToLoop k H).app R).hom.range ↔ g = g' := by
  refine ⟨fun h ↦ inv_mul_eq_one.1
    (eq_one_of_mem_negativeLoopSubgroup_of_mem_range_positiveLoopToLoop
      (mul_mem (inv_mem hg) hg') h), ?_⟩
  rintro rfl
  rw [inv_mul_cancel]
  exact one_mem _

end Loops

section FirstOrder

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]

section Construction

variable {R : Type*} [CommRing R] [Algebra k R] {I : Ideal R}

/-- The product of the negative part of a loop `g` with `g⁻¹`, in the convolution algebra. -/
private noncomputable def negativePartMulInv (g : WithConv (H →ₐ[k] R⸨X⸩)) :
    WithConv (H →ₗ[k] R⸨X⸩) :=
  toConv (HahnSeries.truncLTLinearMap k (0 : ℤ) ∘ₗ g.ofConv.toLinearMap) *
    toConv g⁻¹.ofConv.toLinearMap

/-- The product of the negative part of `g` with `g⁻¹` is a derivation modulo `I⟦t⟧`. -/
private theorem negativePartMulInv_mul_sub_mem (hI : I * I = ⊥) {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ HahnSeries.coeffIdeal I) (a b : H) :
    (negativePartMulInv g).ofConv (a * b) -
        (counit (R := k) a • (negativePartMulInv g).ofConv b +
          counit (R := k) b • (negativePartMulInv g).ofConv a) ∈
      (HahnSeries.coeffIdeal I).restrictScalars k ⊓ lattice k R 0 := by
  have hg' (h : H) : HahnSeries.truncLT 0 (g⁻¹.ofConv h) ∈ HahnSeries.coeffIdeal I := by
    simpa using hg (HopfAlgebra.antipode k h)
  let N : H →ₗ[k] R⸨X⸩ := HahnSeries.truncLTLinearMap k (0 : ℤ) ∘ₗ g.ofConv.toLinearMap
  let Φ : H ⊗[k] H →ₗ[k] R⸨X⸩ :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map N g⁻¹.ofConv.toLinearMap
  let Ψ : H ⊗[k] H →ₗ[k] R⸨X⸩ :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map g.ofConv.toLinearMap g⁻¹.ofConv.toLinearMap
  have hΨ (h : H) : Ψ (comul h) = algebraMap k R⸨X⸩ (counit h) := by
    simpa only [LinearMap.convMul_apply, LinearMap.convOne_apply, Ψ, LinearMap.comp_apply,
      ofConv_toConv] using congrArg (fun f : WithConv (H →ₗ[k] R⸨X⸩) ↦ f.ofConv h)
        (algHom_toConv_mul_toConv_inv g)
  have hΦ (h : H) : (negativePartMulInv g).ofConv h = Φ (comul h) := by
    simp only [negativePartMulInv, LinearMap.convMul_apply, Φ, N, LinearMap.comp_apply]
  have key (s t : H ⊗[k] H) :
      Φ (s * t) - (Ψ s * Φ t + Φ s * Ψ t) ∈
        (HahnSeries.coeffIdeal I).restrictScalars k ⊓ lattice k R 0 := by
    induction s with
    | add s s' hs hs' =>
      convert add_mem hs hs' using 1
      simp only [add_mul, map_add]
      abel
    | tmul x x' =>
      induction t with
      | add t t' ht ht' =>
        convert add_mem ht ht' using 1
        simp only [mul_add, map_add]
        abel
      | tmul y y' =>
        have h := mul_mem_coeffIdeal_inf_lattice hI (mul_mem_coeffIdeal_inf_lattice hI
          (truncLT_mul_sub_mem_coeffIdeal_inf_lattice (k := k) hI (hg x) (hg y)) (hg' x')) (hg' y')
        simp only [add_zero] at h
        convert h using 1
        simp only [Φ, Ψ, N, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul,
          HahnSeries.coe_truncLTLinearMap]
        ring
  have h := key (comul a) (comul b)
  rwa [hΨ, hΨ, ← Bialgebra.comul_mul, mul_comm (Φ _), ← Algebra.smul_def, ← Algebra.smul_def,
    ← hΦ, ← hΦ, ← hΦ] at h

/-- The product of the negative part of `g` with `g⁻¹` has values in `I⸨t⸩`. -/
private theorem negativePartMulInv_mem {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ HahnSeries.coeffIdeal I) (h : H) :
    (negativePartMulInv g).ofConv h ∈ HahnSeries.coeffIdeal I := by
  have hg' (h : H) : (toConv (HahnSeries.truncLTLinearMap k (0 : ℤ) ∘ₗ
      g.ofConv.toLinearMap)).ofConv h ∈ HahnSeries.coeffIdeal I := by
    simpa only [ofConv_toConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      HahnSeries.coe_truncLTLinearMap] using hg h
  rw [negativePartMulInv]
  simpa only [Ideal.mul_top] using LinearMap.convMul_apply_mem_ideal_mul
    (I := HahnSeries.coeffIdeal I) (J := ⊤) (g := toConv g⁻¹.ofConv.toLinearMap) hg'
    (fun _ ↦ Submodule.mem_top) h

/-- The negative part of the product of the negative part of `g` with `g⁻¹`, the tangent vector `δ`
of the module docstring. -/
private noncomputable def negativeTangent (g : WithConv (H →ₐ[k] R⸨X⸩)) : H →ₗ[k] R⸨X⸩ :=
  HahnSeries.truncLTLinearMap k (0 : ℤ) ∘ₗ (negativePartMulInv g).ofConv

private theorem negativeTangent_apply (g : WithConv (H →ₐ[k] R⸨X⸩)) (h : H) :
    negativeTangent g h = HahnSeries.truncLT 0 ((negativePartMulInv g).ofConv h) := by
  rw [negativeTangent, LinearMap.comp_apply, HahnSeries.coe_truncLTLinearMap]

/-- The map `δ` has values in `I⸨t⸩`. -/
private theorem negativeTangent_mem {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ HahnSeries.coeffIdeal I) (h : H) :
    negativeTangent g h ∈ HahnSeries.coeffIdeal I := by
  rw [negativeTangent_apply]
  exact HahnSeries.truncLT_mem_coeffIdeal 0 (negativePartMulInv_mem hg h)

/-- The map `δ` is a derivation at the counit. -/
private theorem negativeTangent_mul (hI : I * I = ⊥) {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ HahnSeries.coeffIdeal I) (a b : H) :
    negativeTangent g (a * b) =
      counit (R := k) a • negativeTangent g b + counit (R := k) b • negativeTangent g a := by
  have h := truncLT_eq_zero_of_mem_lattice (negativePartMulInv_mul_sub_mem hI hg a b).2
  simpa only [negativeTangent_apply, ← HahnSeries.coe_truncLTLinearMap k, map_sub, map_add,
    map_smul, sub_eq_zero] using h

/-- The loop `s * g` is positive if `s = 1 - δ`: it is the sum of the positive part of `g` and
`(D - δ) * g`, for the product `D` of the negative part of `g` with `g⁻¹`, and `(D - δ) * g` has
values in `I⟦t⟧`. -/
private theorem mul_mem_lattice_of_toLinearMap_eq (hI : I * I = ⊥) {g s : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ HahnSeries.coeffIdeal I)
    (hs : toConv s.ofConv.toLinearMap = 1 - toConv (negativeTangent g)) (h : H) :
    (s * g).ofConv h ∈ lattice k R 0 := by
  let T : R⸨X⸩ →ₗ[k] R⸨X⸩ := HahnSeries.truncLTLinearMap k (0 : ℤ)
  let E : WithConv (H →ₗ[k] R⸨X⸩) := negativePartMulInv g - toConv (negativeTangent g)
  let G : WithConv (H →ₗ[k] R⸨X⸩) := toConv g.ofConv.toLinearMap
  have hDG : negativePartMulInv g * G = toConv (T ∘ₗ g.ofConv.toLinearMap) := by
    rw [negativePartMulInv, mul_assoc, algHom_toConv_inv_mul_toConv, mul_one]
  have hsg : toConv (s * g).ofConv.toLinearMap =
      G - toConv (T ∘ₗ g.ofConv.toLinearMap) + E * G := by
    rw [AlgHom.toLinearMap_convMul, hs, sub_mul, sub_mul, one_mul, hDG]
    abel
  have hsg' : (s * g).ofConv h =
      g.ofConv h - HahnSeries.truncLT 0 (g.ofConv h) + (E * G).ofConv h := by
    simpa only [ofConv_add, ofConv_sub, ofConv_toConv, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, HahnSeries.coe_truncLTLinearMap, G, T]
      using LinearMap.congr_fun (congrArg ofConv hsg) h
  have hE (h : H) : E.ofConv h ∈ (HahnSeries.coeffIdeal I).restrictScalars k ⊓ lattice k R 0 := by
    rw [ofConv_sub, ofConv_toConv, LinearMap.sub_apply, Submodule.mem_inf,
      Submodule.restrictScalars_mem]
    refine ⟨sub_mem (negativePartMulInv_mem hg h) (negativeTangent_mem hg h), ?_⟩
    rw [negativeTangent_apply]
    exact sub_truncLT_mem_lattice 0 _
  have hG (h : H) : G.ofConv h ∈ ((HahnSeries.coeffIdeal I).restrictScalars k).comap T := by
    rw [Submodule.mem_comap, HahnSeries.coe_truncLTLinearMap, Submodule.restrictScalars_mem]
    exact hg h
  have hle : ((HahnSeries.coeffIdeal I).restrictScalars k ⊓ lattice k R 0) *
      ((HahnSeries.coeffIdeal I).restrictScalars k).comap T ≤ lattice k R 0 :=
    Submodule.mul_le.2 fun a ha b hb ↦ by
      rw [Submodule.mem_comap, HahnSeries.coe_truncLTLinearMap, Submodule.restrictScalars_mem] at hb
      simpa only [add_zero] using (Submodule.mem_inf.1 (mul_mem_coeffIdeal_inf_lattice hI ha hb)).2
  rw [hsg']
  exact add_mem (sub_truncLT_mem_lattice 0 _) (hle (LinearMap.convMul_apply_mem_mul hE hG h))

/-- Let `I` be an ideal of square zero. A loop `g` over `R` that is positive modulo `I`
becomes positive after multiplication by a strictly negative loop. -/
private theorem exists_mem_negativeLoopSubgroup_mul_mem_lattice (hI : I * I = ⊥)
    {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ HahnSeries.coeffIdeal I) :
    ∃ s ∈ negativeLoopSubgroup k H R, ∀ h, (s * g).ofConv h ∈ lattice k R 0 := by
  have hδ := negativeTangent_mul hI hg
  -- The strictly negative loop `1 - δ`.
  let s : H →ₐ[k] R⸨X⸩ := AlgHom.ofLinearMap
    ((1 : WithConv (H →ₗ[k] R⸨X⸩)).ofConv - negativeTangent g)
    (by
      have h := hδ 1 1
      simp only [Bialgebra.counit_one, one_smul, mul_one, left_eq_add] at h
      simp [h])
    fun a b ↦ by
      have h := HahnSeries.mul_eq_zero_of_mem_coeffIdeal hI (negativeTangent_mem hg a)
        (negativeTangent_mem hg b)
      simp only [LinearMap.sub_apply, hδ, LinearMap.convOne_apply, Bialgebra.counit_mul, map_mul,
        Algebra.smul_def]
      linear_combination -h
  have hs : toConv (toConv s).ofConv.toLinearMap = 1 - toConv (negativeTangent g) := by
    simp only [s, AlgHom.toLinearMap_ofLinearMap, toConv_sub, toConv_ofConv]
  refine ⟨toConv s, mem_negativeLoopSubgroup_iff.2 fun h ↦ ?_,
    mul_mem_lattice_of_toLinearMap_eq hI hg hs⟩
  have h1 : s h - algebraMap k R⸨X⸩ (counit h) = -negativeTangent g h := by simp [s]
  rw [ofConv_toConv, h1, negativeTangent_apply]
  exact neg_mem (truncLT_mem_principalPartSubmodule 0 _)

end Construction

/-- **First-order factorization.** Let `I` be an ideal of square zero of `R`. A loop `g` over `R`
that is positive modulo `I` is the product of a strictly negative loop and a positive loop. -/
theorem exists_mem_negativeLoopSubgroup_inv_mul_mem_range {R : CommAlgCat.{w} k} {I : Ideal R}
    (hI : I * I = ⊥) {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : AlgHom.mapValue (HahnSeries.mapAlgHom (Ideal.Quotient.mkₐ k I)) g ∈
      ((positiveLoopToLoop k H).app (CommAlgCat.of k (R ⧸ I))).hom.range) :
    ∃ g' ∈ negativeLoopSubgroup k H R, g'⁻¹ * g ∈ ((positiveLoopToLoop k H).app R).hom.range := by
  have hT (h : H) : HahnSeries.truncLT 0 (g.ofConv h) ∈ HahnSeries.coeffIdeal I :=
    HahnSeries.truncLT_mem_coeffIdeal_iff.2 fun n hn ↦ by
      have h1 := mem_range_positiveLoopToLoop_app_iff.1 hg h n hn
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, HahnSeries.coeff_mapAlgHom] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  obtain ⟨s, hs, hsg⟩ := exists_mem_negativeLoopSubgroup_mul_mem_lattice hI hT
  refine ⟨s⁻¹, inv_mem hs, ?_⟩
  rw [inv_inv]
  exact mem_range_positiveLoopToLoop_app_iff.2 fun h ↦ mem_lattice_iff.1 (hsg h)

end FirstOrder

section Tangent

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- The loop `1 + ε x` is strictly negative exactly when the tangent vector `x` has values in
principal parts. -/
theorem derivationMulEquivLoopTangentKer_mem_negativeLoopSubgroup_iff {R : Type*} [CommRing R]
    [Algebra k R] {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)} :
    (derivationMulEquivLoopTangentKer k H R (.ofAdd x) : WithConv (H →ₐ[k] R[ε]⸨X⸩)) ∈
        negativeLoopSubgroup k H R[ε] ↔
      x ∈ Bialgebra.tangentValuedIn k H (principalPartSubmodule k R 0) := by
  rw [mem_negativeLoopSubgroup_iff, Bialgebra.mem_tangentValuedIn_iff]
  refine forall_congr' fun h ↦ ?_
  rw [mem_principalPartSubmodule_iff, mem_principalPartSubmodule_iff]
  refine forall₂_congr fun n _ ↦ ?_
  have hinl : (algebraMap k R[ε]⸨X⸩ (counit h)).coeff n =
      inl ((algebraMap k R⸨X⸩ (counit h)).coeff n) := by
    rw [HahnSeries.algebraMap_apply, HahnSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single, algebraMap_eq_inl']
    split_ifs <;> simp
  rw [HahnSeries.coeff_sub, coeff_derivationMulEquivLoopTangentKer_apply_ofConv, hinl,
    add_sub_cancel_left, toAdd_ofAdd]
  exact inr_injective.eq_iff' (inr_zero R)

end Tangent

end TauCeti.HopfAlgebra
