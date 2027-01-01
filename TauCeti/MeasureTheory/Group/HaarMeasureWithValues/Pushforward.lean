/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Pushforward
import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup

/-!
# Transport of Haar measures and Hecke algebras along isomorphisms of topological groups

Let `e : G ≃ₜ* H` be an isomorphism of Hausdorff topological groups. An `A`-valued Haar measure `μ`
on `G` pushes forward to the Haar measure `K ↦ μ(e⁻¹(K))` on `H`
(`TauCeti.HaarMeasureWithValues.pushforward`), integrals and convolutions are compatible with the
pullback `f ↦ f ∘ e` of test functions, and `f ↦ f ∘ e⁻¹` is an isomorphism between the Hecke
algebras of `μ` and of its pushforward (`TauCeti.HeckeAlgebra.congr`), which matches the idempotents
of corresponding compact open subgroups.

This transports statements between two descriptions of the same group, for instance the points of an
affine group over the finite adeles and the restricted product of its local points.

## Main definitions

* `TauCeti.HaarMeasureWithValues.pushforward e μ`: the Haar measure `K ↦ μ(e⁻¹(K))` on `H`.
* `TauCeti.HeckeAlgebra.congr e μ`: the isomorphism of Hecke algebras `f ↦ f ∘ e⁻¹`.

## Main results

* `TauCeti.HaarMeasureWithValues.integral_pushforward`: `∫ f d(e_* μ) = ∫ (f ∘ e) dμ`.
* `TauCeti.HaarMeasureWithValues.pushforward_eq_smul_of_modulus_eq_zpow`: an automorphism of `G`
  scales Haar measures by the inverse of its modulus.
* `TauCeti.HaarMeasureWithValues.comapₗ_convolution_pushforward`: pullback along `e` is
  multiplicative for convolution.
* `TauCeti.HeckeAlgebra.congr_normalizedIndicator`: `congr e μ` sends `e_U` to `e_{e(U)}`.
-/

public section

open LocallyConstant TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable {A G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [T2Space H]

namespace HaarMeasureWithValues

section AddCommMonoid

variable [AddCommMonoid A] [ContinuousConstSMul G G] [ContinuousConstSMul H H] (e : G ≃ₜ* H)

/-- The **pushforward** `e_* μ : K ↦ μ(e⁻¹(K))` of a Haar measure along an isomorphism `e` of
topological groups. -/
def pushforward (μ : HaarMeasureWithValues A G) : HaarMeasureWithValues A H where
  toCompactOpensAddContent :=
    μ.toCompactOpensAddContent.pushforward e.toHomeomorph.toCocompactMap
  map_smul' h K := by
    have hK : CompactOpens.comap e.toHomeomorph.toCocompactMap (h • K) =
        e.symm h • CompactOpens.comap e.toHomeomorph.toCocompactMap K := SetLike.ext fun x ↦ by
      simp [CompactOpens.mem_comap, CompactOpens.mem_smul_iff_inv_smul_mem]
    have := μ.apply_smul (e.symm h) (CompactOpens.comap e.toHomeomorph.toCocompactMap K)
    rw [← hK, ← CompactOpensAddContent.pushforward_apply,
      ← CompactOpensAddContent.pushforward_apply] at this
    exact this

@[simp]
theorem toCompactOpensAddContent_pushforward (μ : HaarMeasureWithValues A G) :
    (μ.pushforward e).toCompactOpensAddContent =
      μ.toCompactOpensAddContent.pushforward e.toHomeomorph.toCocompactMap :=
  (rfl)

/-- The volume of a compact open set for `e_* μ` is the volume of its preimage. -/
theorem pushforward_apply (μ : HaarMeasureWithValues A G) (K : CompactOpens H) :
    μ.pushforward e K = μ (CompactOpens.comap e.toHomeomorph.toCocompactMap K) := by
  simp

/-- If the compact open subgroup `V` of `G` is the preimage of the compact open subgroup `U` of `H`,
then the volume of `U` for `e_* μ` is the volume of `V` for `μ`. -/
theorem pushforward_apply_toCompactOpens (μ : HaarMeasureWithValues A G) {V : OpenSubgroup G}
    (hV : IsCompact (V : Set G)) {U : OpenSubgroup H} (hU : IsCompact (U : Set H))
    (h : ∀ x, e x ∈ U ↔ x ∈ V) :
    μ.pushforward e (U.toCompactOpens hU) = μ (V.toCompactOpens hV) := by
  rw [pushforward_apply]
  refine congrArg μ (SetLike.ext fun x ↦ ?_)
  rw [CompactOpens.mem_comap, OpenSubgroup.mem_toCompactOpens, OpenSubgroup.mem_toCompactOpens]
  exact h x

end AddCommMonoid

/-- **The modulus of an automorphism scales Haar measures.** If the automorphism `φ` of `G` has
modulus `q ^ k` and `u` is a unit of `A` with `u = q`, then `φ_* μ = u ^ (-k) • μ` for every
`A`-valued Haar measure `μ`. -/
theorem pushforward_eq_smul_of_modulus_eq_zpow [Semiring A] [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [T2Space G] {q : ℕ} {u : Aˣ} (hu : (u : A) = q)
    {φ : ContinuousAut G} {k : ℤ} (hk : ContinuousAut.modulus G φ = (q : ℚ≥0) ^ k)
    (μ : HaarMeasureWithValues A G) :
    μ.pushforward φ = ((u ^ (-k) : Aˣ) : A) • μ := by
  refine ext_of_forall_le (U₀ := ⊤) fun W hW _ ↦ ?_
  let V := φ⁻¹ • (⟨W, hW⟩ : CompactOpenSubgroup G)
  rw [μ.pushforward_apply_toCompactOpens φ (V := V.toOpenSubgroup) V.isCompact hW fun x ↦ by
      rw [CompactOpenSubgroup.mem_toOpenSubgroup, ContinuousAut.mem_smul_compactOpenSubgroup_iff,
        ← ContinuousAut.inv_apply, inv_inv, CompactOpenSubgroup.mem_mk],
    μ.apply_toCompactOpens_eq_zpow_mul_of_modulus_eq_zpow hu (φ := φ⁻¹) (k := -k)
      (by rw [map_inv, hk, zpow_neg]) hW _ (ContinuousAut.coe_smul_compactOpenSubgroup _ _),
    toCompactOpensAddContent_smul, CompactOpensAddContent.smul_apply, smul_eq_mul]

variable [CommSemiring A]

/-- **Change of variables** along an isomorphism `e` of topological groups:
`∫ f d(e_* μ) = ∫ (f ∘ e) dμ`. -/
theorem integral_pushforward [ContinuousConstSMul G G] [ContinuousConstSMul H H] {M : Type*}
    [AddCommMonoid M] [Module A M] (e : G ≃ₜ* H) (μ : HaarMeasureWithValues A G)
    (f : compactlySupported A H M) :
    (μ.pushforward e).integral f =
      μ.integral (compactlySupported.comapₗ A M e.toHomeomorph.toCocompactMap f) := by
  rw [toCompactOpensAddContent_pushforward, CompactOpensAddContent.integral_pushforward]

/-- **Pullback along an isomorphism of topological groups is multiplicative for convolution**:
`(f₁ ⋆ f₂) ∘ e = (f₁ ∘ e) ⋆ (f₂ ∘ e)`. -/
theorem comapₗ_convolution_pushforward [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (μ : HaarMeasureWithValues A G) (f₁ f₂ : compactlySupported A H A) :
    compactlySupported.comapₗ A A e.toHomeomorph.toCocompactMap
        ((μ.pushforward e).convolution f₁ f₂) =
      μ.convolution (compactlySupported.comapₗ A A e.toHomeomorph.toCocompactMap f₁)
        (compactlySupported.comapₗ A A e.toHomeomorph.toCocompactMap f₂) := by
  ext x
  rw [compactlySupported.comapₗ_apply, convolution_apply, convolution_apply, integral_pushforward]
  congr 1
  ext y
  simp

end HaarMeasureWithValues

namespace HeckeAlgebra

variable [CommSemiring A] [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup H]

/-- **Hecke algebras of isomorphic topological groups**: for `e : G ≃ₜ* H`, the map `f ↦ f ∘ e⁻¹` is
an isomorphism of nonunital `A`-algebras from the Hecke algebra of `G` with respect to `μ` to that
of `H` with respect to `e_* μ`. -/
noncomputable def congr (e : G ≃ₜ* H) (μ : HaarMeasureWithValues A G) :
    HeckeAlgebra μ ≃ₐ[A] HeckeAlgebra (μ.pushforward e) :=
  .ofLinearEquiv ((linearEquiv μ).trans
    ((compactlySupported.congrLeftₗ A A e.toHomeomorph).trans (linearEquiv _).symm)) fun f₁ f₂ ↦ by
      ext y
      have h := congrArg (fun F ↦ F.val (e.symm y))
        (HaarMeasureWithValues.comapₗ_convolution_pushforward e μ
          (compactlySupported.congrLeftₗ A A e.toHomeomorph f₁.toCompactlySupported)
          (compactlySupported.congrLeftₗ A A e.toHomeomorph f₂.toCompactlySupported))
      have hc (f : compactlySupported A G A) :
          compactlySupported.comapₗ A A e.toHomeomorph.toCocompactMap
            (compactlySupported.congrLeftₗ A A e.toHomeomorph f) = f := by
        ext x
        simp
      rw [hc, hc] at h
      simpa using h.symm

/-- `congr e μ f` is the function `f ∘ e⁻¹`. -/
@[simp]
theorem congr_apply (e : G ≃ₜ* H) (μ : HaarMeasureWithValues A G) (f : HeckeAlgebra μ) (y : H) :
    (congr e μ f).toCompactlySupported.val y = f.toCompactlySupported.val (e.symm y) := by
  simp [congr]

/-- `(congr e μ).symm f` is the function `f ∘ e`. -/
@[simp]
theorem congr_symm_apply (e : G ≃ₜ* H) (μ : HaarMeasureWithValues A G)
    (f : HeckeAlgebra (μ.pushforward e)) (x : G) :
    ((congr e μ).symm f).toCompactlySupported.val x = f.toCompactlySupported.val (e x) := by
  simp [congr]

/-- If the compact open subgroup `V` of `G` is the preimage of the compact open subgroup `U` of `H`,
then the isomorphism `congr e μ` sends the idempotent `e_V` to `e_U`. -/
theorem congr_normalizedIndicator (e : G ≃ₜ* H) (μ : HaarMeasureWithValues A G)
    {V : OpenSubgroup G} {hV : IsCompact (V : Set G)} {U : OpenSubgroup H}
    {hU : IsCompact (U : Set H)} (h : ∀ x, e x ∈ U ↔ x ∈ V)
    (hμV : IsUnit (μ (V.toCompactOpens hV)))
    (hμU : IsUnit (μ.pushforward e (U.toCompactOpens hU))) :
    congr e μ (normalizedIndicator μ V hV hμV) =
      normalizedIndicator (μ.pushforward e) U hU hμU := by
  have hu : hμV.unit = hμU.unit := Units.ext
    (HaarMeasureWithValues.pushforward_apply_toCompactOpens e μ hV hU h).symm
  ext y
  have hy : e.symm y ∈ (V : Set G) ↔ y ∈ (U : Set H) := by
    simpa using (h (e.symm y)).symm
  rw [congr_apply, normalizedIndicator_apply, normalizedIndicator_apply, hu]
  exact Set.indicator_const_eq_indicator_const hy

end HeckeAlgebra

end TauCeti
