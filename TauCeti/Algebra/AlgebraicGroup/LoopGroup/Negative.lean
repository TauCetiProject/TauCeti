/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LieAlgebra
public import TauCeti.RingTheory.LaurentSeries.PrincipalPart
import TauCeti.RingTheory.HahnSeries.CoeffIdeal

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
`g₋ * g⁻¹`. Taking the part with negative exponents is a derivation modulo `I⟦t⟧`, so `δ` is a
tangent vector with values in `I⸨t⸩`. The strictly negative loop is `1 + δ`.

## Main definitions

* `TauCeti.HopfAlgebra.negativeLoopSubgroup k H R`: the subgroup `L⁻⁻G(R)` of `G(R⸨t⸩)`.

## Main results

* `TauCeti.HopfAlgebra.negativeLoopSubgroup_le_comap_mapValue`,
  `TauCeti.HopfAlgebra.negativeLoopSubgroup_le_comap_mapDomain`: naturality in `R` and in `G`.
* `TauCeti.HopfAlgebra.eq_one_of_mem_negativeLoopSubgroup`: `L⁻⁻G(R) ∩ L⁺G(R) = 1`.
* `TauCeti.HopfAlgebra.exists_negativeLoop_inv_mul_mem_range`: the factorization of loops that are
  positive modulo an ideal of square zero.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer_mem_negativeLoopSubgroup_iff`: the Lie
  algebra of `L⁻⁻G` consists of the tangent vectors with values in `t⁻¹R[t⁻¹]`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*.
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
  have hfg : f * g - 1 = (f - 1) * (g - 1) + (f - 1) + (g - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hmul : principalPartSubmodule k R 0 * principalPartSubmodule k R 0 ≤
      principalPartSubmodule k R 0 := Submodule.mul_le.2 fun a ha b hb ↦
    principalPartSubmodule_monotone (by norm_num : (0 + 0 - 1 : ℤ) ≤ 0)
      (mul_mem_principalPartSubmodule ha hb)
  rw [hfg, ofConv_add, ofConv_add, LinearMap.add_apply, LinearMap.add_apply]
  exact add_mem (add_mem (hmul (LinearMap.convMul_apply_mem_mul hf hg h)) (hf h)) (hg h)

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

variable {S : Type*} [CommRing S] [Algebra k S]

/-- A change of coefficients `f : R →ₐ[k] S` maps `L⁻⁻G(R)` to `L⁻⁻G(S)`. -/
theorem negativeLoopSubgroup_le_comap_mapValue (f : R →ₐ[k] S) :
    negativeLoopSubgroup k H R ≤
      (negativeLoopSubgroup k H S).comap (AlgHom.mapValue (HahnSeries.mapAlgHom f)) := by
  intro g hg h
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    ← AlgHom.commutes (HahnSeries.mapAlgHom f), ← map_sub,
    ← RingHom.coe_coe (HahnSeries.mapAlgHom f), HahnSeries.coe_mapAlgHom]
  exact mapRingHom_mem_principalPartSubmodule (f : R →+* S) (hg h)

/-- **Strict negativity descends along jointly injective families.** If the maps `f i : R → S i` are
jointly injective, a loop over `R` is strictly negative as soon as its images over all `S i` are. -/
theorem mem_negativeLoopSubgroup_of_forall_mapValue {ι : Type*} {S : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] (f : ∀ i, R →ₐ[k] S i)
    (hf : ∀ r : R, (∀ i, f i r = 0) → r = 0) {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ i, AlgHom.mapValue (HahnSeries.mapAlgHom (f i)) g ∈ negativeLoopSubgroup k H (S i)) :
    g ∈ negativeLoopSubgroup k H R := by
  refine fun h ↦ mem_principalPartSubmodule_iff.2 fun n hn ↦ hf _ fun i ↦ ?_
  have := coeff_eq_zero_of_mem_principalPartSubmodule (hg i h) hn
  rwa [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    ← AlgHom.commutes (HahnSeries.mapAlgHom (f i)), ← map_sub, HahnSeries.coeff_mapAlgHom] at this

/-- A homomorphism of affine groups, given by `φ : H' →ₐc[k] H`, maps strictly negative loops to
strictly negative loops. -/
theorem negativeLoopSubgroup_le_comap_mapDomain {H' : Type*} [Semiring H']
    [_root_.HopfAlgebra k H'] (φ : H' →ₐc[k] H) :
    negativeLoopSubgroup k H R ≤ (negativeLoopSubgroup k H' R).comap (BialgHom.mapDomain φ) := by
  intro g hg h
  rw [BialgHom.mapDomain_apply_apply, ← CoalgHomClass.counit_comp_apply φ h]
  exact hg (φ h)

/-- **`L⁻⁻G` and `L⁺G` intersect trivially**: a loop that is strictly negative and positive is the
identity. -/
theorem eq_one_of_mem_negativeLoopSubgroup {R : CommAlgCat.{w} k} {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : g ∈ negativeLoopSubgroup k H R)
    (hg' : g ∈ ((positiveLoopToLoop k H).app R).hom.range) : g = 1 := by
  refine ofConv_injective (AlgHom.ext fun h ↦ sub_eq_zero.1 ?_)
  rw [AlgHom.convOne_apply]
  refine Submodule.disjoint_def.1 (disjoint_lattice_principalPartSubmodule (R := k) 0) _
    (mem_lattice_iff.2 fun n hn ↦ ?_) (hg h)
  rw [HahnSeries.coeff_sub, mem_range_positiveLoopToLoop_app_iff.1 hg' h n hn,
    HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne, sub_zero]

/-- Strictly negative loops with the same class modulo `L⁺G(R)` are equal: the map
`L⁻⁻G(R) → LG(R)/L⁺G(R)` is injective. -/
theorem inv_mul_mem_range_positiveLoopToLoop_iff {R : CommAlgCat.{w} k}
    {g g' : WithConv (H →ₐ[k] R⸨X⸩)} (hg : g ∈ negativeLoopSubgroup k H R)
    (hg' : g' ∈ negativeLoopSubgroup k H R) :
    g⁻¹ * g' ∈ ((positiveLoopToLoop k H).app R).hom.range ↔ g = g' := by
  refine ⟨fun h ↦ inv_mul_eq_one.1 (eq_one_of_mem_negativeLoopSubgroup
    (mul_mem (inv_mem hg) hg') h), ?_⟩
  rintro rfl
  rw [inv_mul_cancel]
  exact one_mem _

end Loops

section Truncation

variable {R : Type*} [CommRing R]

/-- The ideal `I⸨t⸩` of `R⸨t⸩`. -/
private noncomputable abbrev loopIdeal (I : Ideal R) : Ideal R⸨X⸩ := HahnSeries.coeffIdeal I

variable {I : Ideal R}

/-- Truncation preserves `I⸨t⸩`. -/
private theorem truncLT_mem_loopIdeal {f : R⸨X⸩} (hf : f ∈ loopIdeal I) :
    HahnSeries.truncLT 0 f ∈ loopIdeal I :=
  HahnSeries.mem_coeffIdeal_iff.2 fun n ↦ by
    rcases lt_or_ge n 0 with hn | hn
    · rw [HahnSeries.coeff_truncLT_of_lt hn]
      exact HahnSeries.mem_coeffIdeal_iff.1 hf n
    · rw [HahnSeries.coeff_truncLT_of_le hn]
      exact zero_mem I

/-- If `I` has square zero, then so does `I⸨t⸩`. -/
private theorem mul_eq_zero_of_mem_loopIdeal (hI : I * I = ⊥) {f g : R⸨X⸩}
    (hf : f ∈ loopIdeal I) (hg : g ∈ loopIdeal I) : f * g = 0 :=
  (Submodule.mem_bot _).1 (HahnSeries.coeffIdeal_mul_eq_bot (Γ := ℤ) hI ▸ Ideal.mul_mem_mul hf hg)

variable (k : Type*) [CommRing k] [Algebra k R]

/-- The `k`-submodule `I⟦t⟧` of `R⸨t⸩`. -/
private noncomputable def positiveLoopIdeal (I : Ideal R) : Submodule k R⸨X⸩ :=
  (loopIdeal I).restrictScalars k ⊓ lattice k R 0

variable {k}

/-- Membership in `I⟦t⟧`, in terms of the lattice over `R`. -/
private theorem mem_positiveLoopIdeal_iff {f : R⸨X⸩} :
    f ∈ positiveLoopIdeal k I ↔ f ∈ loopIdeal I ∧ f ∈ lattice R R 0 :=
  and_congr Iff.rfl (mem_lattice_iff.trans mem_lattice_iff.symm)

/-- Multiplication by a series that is positive modulo an ideal `I` of square zero preserves
`I⟦t⟧`. -/
private theorem mul_mem_positiveLoopIdeal (hI : I * I = ⊥) {w f : R⸨X⸩}
    (hw : w ∈ positiveLoopIdeal k I) (hf : HahnSeries.truncLT 0 f ∈ loopIdeal I) :
    w * f ∈ positiveLoopIdeal k I := by
  rw [mem_positiveLoopIdeal_iff] at hw ⊢
  refine ⟨Ideal.mul_mem_right _ _ hw.1, ?_⟩
  have h := mul_mem_lattice hw.2 (sub_truncLT_mem_lattice (R := R) 0 f)
  rwa [mul_sub, mul_eq_zero_of_mem_loopIdeal hI hw.1 hf, sub_zero, add_zero] at h

/-- **Truncation is a derivation modulo `I⟦t⟧`** on the series that are positive modulo an ideal `I`
of square zero. -/
private theorem truncLT_mul_sub_mem_positiveLoopIdeal (hI : I * I = ⊥) {f g : R⸨X⸩}
    (hf : HahnSeries.truncLT 0 f ∈ loopIdeal I) (hg : HahnSeries.truncLT 0 g ∈ loopIdeal I) :
    HahnSeries.truncLT 0 (f * g) - (f * HahnSeries.truncLT 0 g + HahnSeries.truncLT 0 f * g) ∈
      positiveLoopIdeal k I := by
  set z := f * HahnSeries.truncLT 0 g + HahnSeries.truncLT 0 f * g
  have hzI : z ∈ loopIdeal I :=
    add_mem (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_right _ _ hf)
  have h : f * g = (f - HahnSeries.truncLT 0 f) * (g - HahnSeries.truncLT 0 g) + z := by
    linear_combination -(mul_eq_zero_of_mem_loopIdeal hI hf hg)
  have h' := truncLT_eq_zero_of_mem_lattice (mul_mem_lattice
    (sub_truncLT_mem_lattice (R := R) 0 f) (sub_truncLT_mem_lattice (R := R) 0 g))
  rw [add_zero] at h'
  rw [h, HahnSeries.truncLT_add, h', zero_add, mem_positiveLoopIdeal_iff, ← neg_sub]
  exact ⟨neg_mem (sub_mem hzI (truncLT_mem_loopIdeal hzI)),
    neg_mem (sub_truncLT_mem_lattice 0 z)⟩

end Truncation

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
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ loopIdeal I)
    (hg' : ∀ h, HahnSeries.truncLT 0 (g⁻¹.ofConv h) ∈ loopIdeal I) (a b : H) :
    (negativePartMulInv g).ofConv (a * b) -
        (algebraMap k R⸨X⸩ (counit a) * (negativePartMulInv g).ofConv b +
          (negativePartMulInv g).ofConv a * algebraMap k R⸨X⸩ (counit b)) ∈
      positiveLoopIdeal k I := by
  let N : H →ₗ[k] R⸨X⸩ := HahnSeries.truncLTLinearMap k (0 : ℤ) ∘ₗ g.ofConv.toLinearMap
  let Φ : H ⊗[k] H →ₗ[k] R⸨X⸩ :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map N g⁻¹.ofConv.toLinearMap
  let Ψ : H ⊗[k] H →ₗ[k] R⸨X⸩ :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map g.ofConv.toLinearMap g⁻¹.ofConv.toLinearMap
  have hΨ (h : H) : Ψ (comul h) = algebraMap k R⸨X⸩ (counit h) := by
    have h1 : toConv g.ofConv.toLinearMap * toConv g⁻¹.ofConv.toLinearMap = 1 := by
      rw [← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne]
    exact congrArg (fun f : WithConv (H →ₗ[k] R⸨X⸩) ↦ f.ofConv h) h1
  have key (s t : H ⊗[k] H) :
      Φ (s * t) - (Ψ s * Φ t + Φ s * Ψ t) ∈ positiveLoopIdeal k I := by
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
        have h := mul_mem_positiveLoopIdeal hI (mul_mem_positiveLoopIdeal hI
          (truncLT_mul_sub_mem_positiveLoopIdeal (k := k) hI (hg x) (hg y)) (hg' x')) (hg' y')
        convert h using 1
        simp only [Φ, Ψ, N, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul,
          HahnSeries.coe_truncLTLinearMap]
        ring
  have h := key (comul a) (comul b)
  rwa [hΨ, hΨ, ← Bialgebra.comul_mul] at h

/-- The product of the negative part of `g` with `g⁻¹` has values in `I⸨t⸩`. -/
private theorem negativePartMulInv_mem {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ loopIdeal I) (h : H) :
    (negativePartMulInv g).ofConv h ∈ loopIdeal I :=
  (Submodule.mul_le.2 fun _ ha b _ ↦ Ideal.mul_mem_right b (loopIdeal I) ha :
    (loopIdeal I).restrictScalars k * ⊤ ≤ (loopIdeal I).restrictScalars k) <|
      LinearMap.convMul_apply_mem_mul hg (fun _ ↦ Submodule.mem_top) h

/-- The negative part of the product of the negative part of `g` with `g⁻¹` is a derivation. -/
private theorem truncLT_negativePartMulInv_mul (hI : I * I = ⊥) {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ loopIdeal I)
    (hg' : ∀ h, HahnSeries.truncLT 0 (g⁻¹.ofConv h) ∈ loopIdeal I) (a b : H) :
    HahnSeries.truncLT 0 ((negativePartMulInv g).ofConv (a * b)) =
      algebraMap k R⸨X⸩ (counit a) * HahnSeries.truncLT 0 ((negativePartMulInv g).ofConv b) +
        HahnSeries.truncLT 0 ((negativePartMulInv g).ofConv a) * algebraMap k R⸨X⸩ (counit b) := by
  have h := truncLT_eq_zero_of_mem_lattice
    (mem_positiveLoopIdeal_iff.1 (negativePartMulInv_mul_sub_mem hI hg hg' a b)).2
  rw [← HahnSeries.coe_truncLTLinearMap k, map_sub, map_add, sub_eq_zero,
    mul_comm _ (algebraMap k R⸨X⸩ (counit b)), ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
    map_smul, Algebra.smul_def, Algebra.smul_def] at h
  rw [mul_comm _ (algebraMap k R⸨X⸩ (counit b)), ← HahnSeries.coe_truncLTLinearMap k]
  exact h

/-- Let `I` be an ideal of square zero. A loop `g` over `R` such that `g` and `g⁻¹` are positive
modulo `I` becomes positive after multiplication by a strictly negative loop. -/
private theorem exists_negativeLoop_mul_mem_lattice (hI : I * I = ⊥)
    {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : ∀ h, HahnSeries.truncLT 0 (g.ofConv h) ∈ loopIdeal I)
    (hg' : ∀ h, HahnSeries.truncLT 0 (g⁻¹.ofConv h) ∈ loopIdeal I) :
    ∃ s ∈ negativeLoopSubgroup k H R, ∀ h, (s * g).ofConv h ∈ lattice R R 0 := by
  let T : R⸨X⸩ →ₗ[k] R⸨X⸩ := HahnSeries.truncLTLinearMap k (0 : ℤ)
  let D := negativePartMulInv g
  let δ : H →ₗ[k] R⸨X⸩ := T ∘ₗ D.ofConv
  have hδI (h : H) : δ h ∈ loopIdeal I := truncLT_mem_loopIdeal (negativePartMulInv_mem hg h)
  have hδ (a b : H) : δ (a * b) = algebraMap k R⸨X⸩ (counit a) * δ b +
      δ a * algebraMap k R⸨X⸩ (counit b) := truncLT_negativePartMulInv_mul hI hg hg' a b
  -- The strictly negative loop `1 - δ`.
  let s : H →ₐ[k] R⸨X⸩ := AlgHom.ofLinearMap ((1 : WithConv (H →ₗ[k] R⸨X⸩)).ofConv - δ)
    (by
      have h := hδ 1 1
      simp only [Bialgebra.counit_one, map_one, one_mul, mul_one, left_eq_add] at h
      simp [h])
    fun a b ↦ by
      have h := mul_eq_zero_of_mem_loopIdeal hI (hδI a) (hδI b)
      simp only [LinearMap.sub_apply, hδ, LinearMap.convOne_apply, Bialgebra.counit_mul, map_mul]
      linear_combination -h
  refine ⟨toConv s, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : s h - algebraMap k R⸨X⸩ (counit h) = -δ h := by simp [s]
    exact h1 ▸ neg_mem (truncLT_mem_principalPartSubmodule 0 _)
  -- The loop `s * g` is the sum of the positive part of `g` and `(D - δ) * g`, with values in
  -- `I⟦t⟧`.
  let G : WithConv (H →ₗ[k] R⸨X⸩) := toConv g.ofConv.toLinearMap
  have hDG : D * G = toConv (T ∘ₗ g.ofConv.toLinearMap) := by
    have h1 : toConv g⁻¹.ofConv.toLinearMap * G = 1 := by
      rw [← AlgHom.toLinearMap_convMul, inv_mul_cancel, AlgHom.toLinearMap_convOne]
    exact (mul_assoc _ _ _).trans ((congrArg _ h1).trans (mul_one _))
  have hs : toConv (toConv s * g).ofConv.toLinearMap =
      G - toConv (T ∘ₗ g.ofConv.toLinearMap) + (D - toConv δ) * G := by
    have h1 : toConv s.toLinearMap = 1 - toConv δ := rfl
    rw [AlgHom.toLinearMap_convMul, h1, sub_mul, sub_mul, one_mul, hDG]
    abel
  have h2 : ((D - toConv δ) * G).ofConv h ∈ positiveLoopIdeal k I :=
    (Submodule.mul_le.2 fun a ha b hb ↦ mul_mem_positiveLoopIdeal hI ha hb :
      positiveLoopIdeal k I * ((loopIdeal I).restrictScalars k).comap T ≤ _) <|
        LinearMap.convMul_apply_mem_mul (fun h ↦ mem_positiveLoopIdeal_iff.2
          ⟨sub_mem (negativePartMulInv_mem hg h) (hδI h), sub_truncLT_mem_lattice 0 _⟩) hg h
  have h3 := congrArg (fun f : WithConv (H →ₗ[k] R⸨X⸩) ↦ f.ofConv h) hs
  exact h3 ▸ add_mem (sub_truncLT_mem_lattice 0 _) (mem_positiveLoopIdeal_iff.1 h2).2

end Construction

/-- **First-order factorization.** Let `I` be an ideal of square zero of `R`. A loop `g` over `R`
that is positive modulo `I` is the product of a strictly negative loop and a positive loop. -/
theorem exists_negativeLoop_inv_mul_mem_range {R : CommAlgCat.{w} k} {I : Ideal R}
    (hI : I * I = ⊥) {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : AlgHom.mapValue (HahnSeries.mapAlgHom (Ideal.Quotient.mkₐ k I)) g ∈
      ((positiveLoopToLoop k H).app (CommAlgCat.of k (R ⧸ I))).hom.range) :
    ∃ g' ∈ negativeLoopSubgroup k H R, g'⁻¹ * g ∈ ((positiveLoopToLoop k H).app R).hom.range := by
  have hT {f : WithConv (H →ₐ[k] R⸨X⸩)}
      (hf : AlgHom.mapValue (HahnSeries.mapAlgHom (Ideal.Quotient.mkₐ k I)) f ∈
        ((positiveLoopToLoop k H).app (CommAlgCat.of k (R ⧸ I))).hom.range) (h : H) :
      HahnSeries.truncLT 0 (f.ofConv h) ∈ loopIdeal I :=
    HahnSeries.mem_coeffIdeal_iff.2 fun n ↦ by
      rcases lt_or_ge n 0 with hn | hn
      · rw [HahnSeries.coeff_truncLT_of_lt hn]
        have h1 := mem_range_positiveLoopToLoop_app_iff.1 hf h n hn
        rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
          HahnSeries.coeff_mapAlgHom] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.1 h1
      · rw [HahnSeries.coeff_truncLT_of_le hn]
        exact zero_mem I
  obtain ⟨s, hs, hsg⟩ := exists_negativeLoop_mul_mem_lattice hI (hT hg)
    (hT (map_inv (AlgHom.mapValue (H := H) (HahnSeries.mapAlgHom
      (Γ := ℤ) (Ideal.Quotient.mkₐ k I))) g ▸ inv_mem hg))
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
