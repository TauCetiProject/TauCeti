/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.JordanChevalley
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
import Mathlib.RingTheory.Artinian.Instances
import TauCeti.LinearAlgebra.GeneralLinearGroup.Center
import TauCeti.LinearAlgebra.Semisimple
import TauCeti.RingTheory.Adjoin.Unit

/-!
# Semisimple linear automorphisms

* `LinearMap.GeneralLinearGroup.IsSemisimple`: a linear automorphism is semisimple when its
  underlying endomorphism is semisimple.
* `LinearMap.GeneralLinearGroup.IsSemisimple.inv` and `.zpow`: semisimple automorphisms are closed
  under inverses and integer powers.
* `LinearMap.GeneralLinearGroup.isSemisimple_pow_iff` and `isSemisimple_zpow_iff`: a power is
  semisimple exactly when the original automorphism is, if the exponent is nonzero in the field.
* `LinearMap.GeneralLinearGroup.isSemisimple_of_orderOf_mk_center_ne_zero`: over a field, an
  automorphism whose order modulo the centre is nonzero in the field is semisimple.
* `LinearMap.GeneralLinearGroup.IsSemisimple.mul_of_commute`: commuting semisimple automorphisms
  have semisimple product.
* `LinearMap.GeneralLinearGroup.IsSemisimple.exists_eq_add_sub_of_conj`: a space of endomorphisms
  stable under conjugation by a semisimple automorphism of a finite-dimensional space over a perfect
  field is the sum of the fixed space and the image of `1 - ψ`, where `ψ` is the conjugation.
-/

public section

namespace LinearMap.GeneralLinearGroup

open Module

universe u v

section Definitions

variable {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V] [Module K V]

/-- A linear automorphism is semisimple if its underlying linear endomorphism is semisimple. -/
def IsSemisimple (g : GeneralLinearGroup K V) : Prop :=
  Module.End.IsSemisimple (g : End K V)

/-- Semisimplicity of a linear automorphism means semisimplicity of its underlying
endomorphism. -/
theorem isSemisimple_def (g : GeneralLinearGroup K V) :
    IsSemisimple g ↔ Module.End.IsSemisimple (g : End K V) :=
  Iff.rfl

/-- The identity automorphism is semisimple. -/
@[simp]
theorem isSemisimple_one [IsSemisimpleModule K V] :
    IsSemisimple (1 : GeneralLinearGroup K V) := by
  unfold IsSemisimple
  exact Module.End.isSemisimple_id

/-- A linear automorphism that is both semisimple and unipotent is the identity, over any
commutative ring. -/
theorem IsSemisimple.eq_one_of_isUnipotent {g : GeneralLinearGroup K V} (hg : IsSemisimple g)
    (hu : IsUnipotent g) : g = 1 := by
  rw [isSemisimple_def] at hg
  have hs : Module.End.IsSemisimple ((g : End K V) - 1) := by
    simpa using (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : K))).mpr hg
  exact Units.ext (sub_eq_zero.mp
    (Module.End.eq_zero_of_isNilpotent_isSemisimple ((isUnipotent_def g).mp hu) hs))

end Definitions

section Field

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- An automorphism `g` of a vector space, of any dimension, whose order modulo the centre is
nonzero in the field `K` (so it is finite and prime to the characteristic) is semisimple: for `n`
this order, `g ^ n` is a scalar `a`, so `g` is a root of the separable polynomial `X ^ n - a`. -/
theorem isSemisimple_of_orderOf_mk_center_ne_zero {g : GeneralLinearGroup K V}
    (hg : (orderOf (QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup K V)) g) : K) ≠ 0) :
    IsSemisimple g := by
  have hmem := pow_orderOf_eq_one (QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup K V)) g)
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  obtain ⟨a, ha⟩ := mem_center_iff_exists_eq_smul_one.mp hmem
  rw [isSemisimple_def]
  cases subsingleton_or_nontrivial V
  · rw [Subsingleton.elim (g : End K V) 0]
    exact Module.End.isSemisimple_zero
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (g ^ _).ne_zero (ha.trans (zero_smul K _))
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C a hg ha0).squarefree ?_
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← Units.val_pow_eq_pow_val, ha,
    Algebra.algebraMap_eq_smul_one, sub_self]

variable [FiniteDimensional K V]

/-- The inverse of a semisimple linear automorphism is semisimple. -/
theorem IsSemisimple.inv {g : GeneralLinearGroup K V} (hg : IsSemisimple g) :
    IsSemisimple g⁻¹ := by
  rw [isSemisimple_def] at hg ⊢
  exact hg.of_mem_adjoin_singleton
    (Units.inv_mem_adjoin g (IsIntegral.of_finite K (g : End K V)))

/-- A linear automorphism is semisimple if and only if its inverse is semisimple. -/
@[simp]
theorem isSemisimple_inv_iff (g : GeneralLinearGroup K V) :
    IsSemisimple g⁻¹ ↔ IsSemisimple g := by
  constructor
  · intro hg
    have := hg.inv
    rwa [inv_inv] at this
  · exact IsSemisimple.inv

/-- Every natural power of a semisimple linear automorphism is semisimple. -/
theorem IsSemisimple.pow {g : GeneralLinearGroup K V} (hg : IsSemisimple g) (n : ℕ) :
    IsSemisimple (g ^ n) := by
  rw [isSemisimple_def] at hg ⊢
  simpa only [Units.val_pow_eq_pow_val] using hg.pow n

/-- Every integer power of a semisimple linear automorphism is semisimple. -/
theorem IsSemisimple.zpow {g : GeneralLinearGroup K V} (hg : IsSemisimple g) (n : ℤ) :
    IsSemisimple (g ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hg.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hg.pow n.succ).inv

open Polynomial in
/-- A power `g ^ n` with `n` nonzero in `K` is semisimple exactly when `g` is. -/
theorem isSemisimple_pow_iff {n : ℕ} (hn : (n : K) ≠ 0) (g : GeneralLinearGroup K V) :
    IsSemisimple (g ^ n) ↔ IsSemisimple g := by
  refine ⟨fun hgn ↦ ?_, fun hg ↦ hg.pow n⟩
  rw [isSemisimple_def] at hgn ⊢
  -- `R = K[X] ⧸ (minpoly h)` for `h = g ^ n` is a reduced finite `K`-algebra whose root `r` is a
  -- unit, so `S = R[Y] ⧸ (Y ^ n - r)` is reduced too, `Y ^ n - r` being separable. Evaluating
  -- `Y` at `g` then kills the (squarefree) minimal polynomial of the root of `S`.
  set h : End K V := ↑(g ^ n) with h_def
  have hgh : Commute h (g : End K V) := by
    rw [h_def, Units.val_pow_eq_pow_val]; exact (Commute.refl _).pow_left n
  let R := K[X] ⧸ Ideal.span {minpoly K h}
  have : Module.Finite K R := (AdjoinRoot.powerBasis' <| minpoly.monic <| .of_finite K h).finite
  have : IsArtinianRing R := .of_finite K R
  have : IsReduced R := AdjoinRoot.isReduced_iff_isRadical.mpr hgn.minpoly_squarefree.isRadical
  obtain ⟨s, hs⟩ : ∃ s : K[X], aeval h s = ↑(g ^ n)⁻¹ := by
    rw [← AlgHom.mem_range, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact Units.inv_mem_adjoin _ (IsIntegral.of_finite K h)
  have hr : (Ideal.Quotient.mk _ X : R) * Ideal.Quotient.mk _ s = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine minpoly.dvd K h ?_
    rw [map_sub, map_mul, aeval_X, hs, map_one, h_def, Units.mul_inv, sub_self]
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one _ hr
  let S := AdjoinRoot (X ^ n - C (u : R))
  have : Module.Finite R S :=
    (AdjoinRoot.powerBasis' <| monic_X_pow_sub_C _ <| by rintro rfl; simp at hn).finite
  have : Module.Finite K S := .trans R S
  have : IsReduced S := AdjoinRoot.isReduced_iff_isRadical.mpr <|
    (separable_X_pow_sub_C_unit u <| by
      simpa using hn.isUnit.map (algebraMap K R)).squarefree.isRadical
  have hker : ∀ a ∈ Ideal.span {minpoly K h}, aeval h a = 0 := fun a ha ↦ by
    rwa [Ideal.span, ← minpoly.ker_aeval_eq_span_minpoly, RingHom.mem_ker] at ha
  let φR : R →ₐ[K] End K V := Ideal.Quotient.liftₐ _ (aeval h) hker
  have hφR (p : K[X]) : φR (Ideal.Quotient.mk _ p) = aeval h p :=
    AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ _ hker) p
  let ψ : R[X] →ₐ[K] End K V := eval₂AlgHom φR g fun a ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hφR]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton K h)
      hgh.symm).symm
  let q := minpoly K (AdjoinRoot.root (X ^ n - C (u : R)))
  obtain ⟨b, hb⟩ : X ^ n - C (u : R) ∣ q.map (algebraMap K R) := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_map_algebraMap, minpoly.aeval]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((minpoly.isRadical K _).squarefree <| minpoly.ne_zero <| .of_finite K _) (p := q) ?_
  have h0 : ψ (X ^ n - C (u : R)) = 0 := by simp [ψ, hu, hφR, h_def]
  simpa only [ψ, eval₂AlgHom_apply, eval₂_map, AlgHom.comp_algebraMap_of_tower, ← aeval_def]
    using (congrArg ψ hb).trans (by rw [map_mul, h0, zero_mul])

/-- An integer power `g ^ n` with `n` nonzero in `K` is semisimple exactly when `g` is. -/
theorem isSemisimple_zpow_iff {n : ℤ} (hn : (n : K) ≠ 0) (g : GeneralLinearGroup K V) :
    IsSemisimple (g ^ n) ↔ IsSemisimple g := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]
    exact isSemisimple_pow_iff (by simpa using hn) g
  · rw [zpow_neg, zpow_natCast, isSemisimple_inv_iff]
    exact isSemisimple_pow_iff (by simpa using hn) g

section PerfectField

variable [PerfectField K]

/-- The product of two commuting semisimple linear automorphisms is semisimple. -/
theorem IsSemisimple.mul_of_commute {g h : GeneralLinearGroup K V}
    (hg : IsSemisimple g) (hh : IsSemisimple h) (hcomm : Commute g h) :
    IsSemisimple (g * h) := by
  rw [isSemisimple_def] at hg hh ⊢
  rw [Units.val_mul]
  exact hg.mul_of_commute hcomm.units_val hh

/-- **Conjugation by a semisimple automorphism.** Let `g` be a semisimple automorphism of a
finite-dimensional space `V` over a perfect field, and let `ψ` be the restriction of the conjugation
`h ↦ g h g⁻¹` to a space `D` of endomorphisms of `V`. Then `D` is the sum of the fixed space of `ψ`
and the image of `1 - ψ`. -/
theorem IsSemisimple.exists_eq_add_sub_of_conj {g : GeneralLinearGroup K V} (hg : IsSemisimple g)
    {D : Type*} [AddCommGroup D] [Module K D] {δ : D →ₗ[K] End K V} (hδ : Function.Injective δ)
    {ψ : D →ₗ[K] D} (h : ∀ x, δ (ψ x) * g = g * δ x) (y : D) :
    ∃ c x, ψ c = c ∧ y = c + (x - ψ x) := by
  have hT := Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : K)).mpr
    (((isSemisimple_def g).mp hg).mulLeft_comp_mulRight ((isSemisimple_def _).mp hg.inv))
  have hss : Module.End.IsSemisimple (ψ - 1 : End K D) := by
    refine hT.of_injective δ hδ (LinearMap.ext fun x ↦ ?_)
    have h : δ (ψ x) = g * (δ x * (↑g⁻¹ : End K V)) := by
      rw [← mul_assoc, Units.eq_mul_inv_iff_mul_eq, h]
    simp [h]
  obtain ⟨c, hc, _, ⟨x, rfl⟩, hcx⟩ := Submodule.mem_sup.mp
    (hss.isCompl_ker_range.sup_eq_top.ge (Submodule.mem_top (x := y)))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hc
  refine ⟨c, -x, hc, ?_⟩
  rw [← hcx, LinearMap.sub_apply, one_apply_eq_self, map_neg]
  abel

end PerfectField

end Field

end LinearMap.GeneralLinearGroup
