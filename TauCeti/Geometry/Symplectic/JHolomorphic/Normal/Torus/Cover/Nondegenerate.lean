/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Quotient
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.PhaseFrame

/-!
# Embedded tori that are nondegenerate on all finite covers

Taubes's count of pseudoholomorphic curves in a symplectic four-manifold counts an embedded
square-zero torus `C` together with its multiple covers. For this the normal operator
`∂bar + ν + μ conj` of `C` must be nondegenerate on every finite unbranched cover of `C`, twisted by
every real sign line. This file defines this condition for a framed torus `T`
(`TauCeti.NormallyFramedTorus`), uniformized as `ℂ ⧸ Λ`: a finite cover is `ℂ ⧸ Λ'` for a sublattice
`Λ' ≤ Λ` of finite index, a sign line is a character `χ : Λ' → ℤ/2`, and the condition is that
`∂bar v + ν v + μ conj v = 0` has no nonzero solution `v` on `ℂ` twisted by `χ` along `Λ'`.

* The condition is **a property of the image** of the torus in `X`
  (`TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq`). For two framed tori with
  the same image, the normal operators differ by an affine change of variable `z ↦ b + a z` with
  `a Λ' = Λ` and a change of frame `g`
  (`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_range_eq`), and `v ↦ g⁻¹ v (b + a z)`
  carries the twisted solutions on a cover of the first to those on a cover of the second.
* It makes all the **twisted determinant signs** of the torus and of its covers nonzero, so the
  signs of the covers are determined by those of the torus
  (`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.torusTwistSign_eq_coverTwistSign`).

## Main definitions

* `TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`: the normal operator is nondegenerate on all
  finite covers with all twists.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

/-- If `v` solves `∂bar v + ν v + μ conj v = 0`, then `g⁻¹ v (b + a z)` solves the equation with
the coefficients `conj a ν (b + a z) + ∂bar g / g` and `conj a μ (b + a z) conj g / g`. -/
private theorem inv_mul_comp_affine_mem_contDiffCauchyRiemannKernel {ν μ ν' μ' g v : ℂ → ℂ}
    {a b : ℂ} (hg : ContDiff ℝ 1 g) (hg₀ : ∀ z, g z ≠ 0)
    (hν' : ∀ z, ν' z = conj a * ν (b + a * z) + conjWirtingerDeriv g z 1 / g z)
    (hμ' : ∀ z, μ' z = conj a * μ (b + a * z) * conj (g z) / g z)
    (hv : v ∈ contDiffCauchyRiemannKernel ν μ) :
    (g⁻¹ * fun z ↦ v (b + a * z)) ∈ contDiffCauchyRiemannKernel ν' μ' := by
  obtain ⟨hv, hvc⟩ := mem_contDiffCauchyRiemannKernel.1 hv
  obtain ⟨hvd, hv⟩ := mem_cauchyRiemannKernel.1 hv
  have hφ : ContDiff ℝ 1 fun z : ℂ ↦ b + a * z :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hgw : g * (g⁻¹ * fun z ↦ v (b + a * z)) = fun z ↦ v (b + a * z) :=
    funext fun z ↦ mul_inv_cancel_left₀ (hg₀ z) _
  refine mem_contDiffCauchyRiemannKernel.2 ⟨?_, (hg.inv hg₀).mul (hvc.comp hφ)⟩
  rw [funext hν', funext hμ', ← mul_mem_cauchyRiemannKernel_iff (hg.differentiable one_ne_zero) hg₀
    (ν := fun z ↦ conj a * ν (b + a * z)) (μ := fun z ↦ conj a * μ (b + a * z)), hgw,
    mem_cauchyRiemannKernel]
  refine ⟨(hvc.comp hφ).differentiable one_ne_zero, fun z ↦ ?_⟩
  have hd : HasDerivAt (fun z : ℂ ↦ b + a * z) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_add b
  have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (conjWirtingerDeriv_comp_eq_conj_smul (hvd _) hd)
  rw [show (fun z ↦ v (b + a * z)) = v ∘ fun z ↦ b + a * z from rfl]
  refine (congrArg (· + _ + _) h).trans ?_
  simp only [smul_apply, smul_eq_mul]
  linear_combination conj a * hv (b + a * z)

namespace NormallyFramedTorus

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

/-- A framed torus is **nondegenerate on all finite covers** if its normal operator
`∂bar + ν + μ conj`, pulled back to any finite unbranched cover `ℂ ⧸ Λ'` of the torus `ℂ ⧸ Λ` and
twisted by any sign character `χ` of `Λ'`, has trivial kernel: `∂bar v + ν v + μ conj v = 0` has no
nonzero `C¹` solution `v` on `ℂ` with `v (z + g) = (-1) ^ χ g • v z` for `g ∈ Λ'`. The normal
operator has index zero, so this is the nondegeneracy of all these operators. -/
def IsNondegenerateOnCovers (T : NormallyFramedTorus J hW) : Prop :=
  ∀ Λ' ≤ T.lattice, Λ'.relIndex T.lattice ≠ 0 → ∀ χ : Λ' →+ ZMod 2,
    signTwisted ℝ Λ'.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ torusLinearCoeff T.normalOperator z)
        (fun z : ℂ ↦ torusConjCoeff T.normalOperator z) = ⊥

theorem isNondegenerateOnCovers_iff {T : NormallyFramedTorus J hW} :
    T.IsNondegenerateOnCovers ↔
      ∀ Λ' ≤ T.lattice, Λ'.relIndex T.lattice ≠ 0 → ∀ χ : Λ' →+ ZMod 2,
        signTwisted ℝ Λ'.subtype χ ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ torusLinearCoeff T.normalOperator z)
            (fun z : ℂ ↦ torusConjCoeff T.normalOperator z) = ⊥ :=
  Iff.rfl

/-- Nondegeneracy on all finite covers depends only on the lattice and on the coefficients of the
normal operator, even for tori that are pseudoholomorphic for different structures. -/
theorem isNondegenerateOnCovers_iff_of_torusCoeff_eq {J' : SmoothAlmostComplexStructure I' X}
    {T : NormallyFramedTorus J hW} {T' : NormallyFramedTorus J' hW} (hΛ : T'.lattice = T.lattice)
    (hν : ∀ z : ℂ, torusLinearCoeff T'.normalOperator z = torusLinearCoeff T.normalOperator z)
    (hμ : ∀ z : ℂ, torusConjCoeff T'.normalOperator z = torusConjCoeff T.normalOperator z) :
    T'.IsNondegenerateOnCovers ↔ T.IsNondegenerateOnCovers := by
  rw [isNondegenerateOnCovers_iff, isNondegenerateOnCovers_iff, funext hν, funext hμ, hΛ]

variable [I'.Boundaryless] [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- One direction of `TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq`. -/
private theorem IsNondegenerateOnCovers.of_range_eq {T T' : NormallyFramedTorus J hW}
    (hT' : T'.IsNondegenerateOnCovers)
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) : T.IsNondegenerateOnCovers := by
  obtain ⟨a, ha, hΛ, b, g, hg, hg₀, hν', hμ'⟩ := T.exists_torusCoeff_eq_of_range_eq T' h
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  intro Λ₁ hΛ₁ h₁ χ
  -- The cover `ℂ ⧸ Λ₁` of `T` corresponds to the cover `ℂ ⧸ Λ₂` of `T'` with `a Λ₂ = Λ₁`.
  let m : ℂ →+ ℂ := AddMonoidHom.mulLeft a
  let Λ₂ : AddSubgroup ℂ := Λ₁.comap m
  have hΛ₂ : Λ₂ ≤ T'.lattice := fun z hz ↦ (hΛ z).1 (hΛ₁ hz)
  have hmap : T'.lattice.map m = T.lattice := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨a⁻¹ * z, (hΛ _).1 (by rwa [mul_inv_cancel_left₀ ha]),
      mul_inv_cancel_left₀ ha z⟩⟩
    rintro ⟨w, hw, rfl⟩
    exact (hΛ w).2 hw
  have h₂ : Λ₂.relIndex T'.lattice ≠ 0 := by rwa [AddSubgroup.relIndex_comap, hmap]
  have hgc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ ↦ g z :=
    hg.comp (T'.lattice.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiff
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  obtain ⟨hvχ, hv⟩ := Submodule.mem_inf.1 hv
  have hu := inv_mul_comp_affine_mem_contDiffCauchyRiemannKernel (a := a) (b := b)
    (g := fun z : ℂ ↦ g z) (ν' := fun z : ℂ ↦ torusLinearCoeff T'.normalOperator z)
    (μ' := fun z : ℂ ↦ torusConjCoeff T'.normalOperator z)
    (hgc.contDiff.of_le (by simp)) (fun z ↦ hg₀ z)
    (fun z ↦ by
      rw [hν', torusDilation_mk, ← QuotientAddGroup.mk_add,
        dbarFunction_ofComplexManifold_quotientMk_apply])
    (fun z ↦ by rw [hμ', torusDilation_mk, ← QuotientAddGroup.mk_add]) hv
  have huχ : ((fun z : ℂ ↦ g z)⁻¹ * fun z ↦ v (b + a * z)) ∈
      signTwisted ℝ Λ₂.subtype (χ.comp (m.addSubgroupComap Λ₁)) := by
    refine mem_signTwisted.2 fun w z ↦ ?_
    have h₃ := mem_signTwisted.1 hvχ (m.addSubgroupComap Λ₁ w) (b + a * z)
    have h₄ : b + a * z + Λ₁.subtype (m.addSubgroupComap Λ₁ w) = b + a * (z + Λ₂.subtype w) :=
      (add_assoc _ _ _).trans (congrArg (b + ·) (mul_add a z w).symm)
    rw [h₄] at h₃
    rw [Pi.mul_apply, Pi.mul_apply, h₃, Pi.inv_apply, Pi.inv_apply, AddSubgroup.coe_subtype,
      QuotientAddGroup.mk_add_of_mem z (hΛ₂ w.property), AddMonoidHom.comp_apply, Units.smul_def,
      Units.smul_def, mul_smul_comm]
  have h0 := (Submodule.eq_bot_iff _).1 (hT' Λ₂ hΛ₂ h₂ _) _ (Submodule.mem_inf.2 ⟨huχ, hu⟩)
  funext z
  have := congrFun h0 (a⁻¹ * (z - b))
  simpa [hg₀, mul_inv_cancel_left₀ ha] using this

/-- **Nondegeneracy on all finite covers is a property of the image.** Of two framed
pseudoholomorphic tori with the same image in `X`, one is nondegenerate on all finite covers exactly
when the other is. -/
theorem isNondegenerateOnCovers_iff_of_range_eq {T T' : NormallyFramedTorus J hW}
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) :
    T.IsNondegenerateOnCovers ↔ T'.IsNondegenerateOnCovers :=
  ⟨fun hT ↦ hT.of_range_eq h.symm, fun hT' ↦ hT'.of_range_eq h⟩

namespace IsNondegenerateOnCovers

variable {T : NormallyFramedTorus J hW} (hT : T.IsNondegenerateOnCovers)

include hT

/-- The twisted signs of a torus that is nondegenerate on all finite covers are nonzero. -/
theorem twistSign_ne_zero (χ : T.lattice →+ ZMod 2) : T.twistSign χ ≠ 0 := by
  rw [Ne, twistSign_eq_zero_iff, not_not]
  exact hT _ le_rfl (by simp) χ

variable {Λ' : AddSubgroup ℂ} [DiscreteTopology Λ'] [IsZLattice ℝ Λ'.toIntSubmodule]
  (hΛ' : Λ' ≤ T.lattice) (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  {ν' μ' : ℂ ⧸ Λ' → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
  (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  (hν'_eq : ∀ z : ℂ, ν' z = torusLinearCoeff T.normalOperator z)
  (hμ'_eq : ∀ z : ℂ, μ' z = torusConjCoeff T.normalOperator z)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)

include hΛ' hν'_eq hμ'_eq

omit [I'.Boundaryless] [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The twisted signs of the covers are nonzero.** If a torus `ℂ ⧸ Λ` is nondegenerate on all
finite covers, then for every full sublattice `Λ' ≤ Λ` the determinant signs
`TauCeti.torusTwistSign` of its normal operator pulled back to `ℂ ⧸ Λ'` are nonzero. -/
theorem torusTwistSign_ne_zero (χ : Λ' →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top χ ≠ 0 := by
  rw [Ne, torusTwistSign_eq_zero_iff, not_not, funext hν'_eq, funext hμ'_eq]
  exact hT Λ' hΛ' (IsZLattice.relIndex_ne_zero_of_le (L₁ := Λ'.toIntSubmodule)
    (L₂ := T.lattice.toIntSubmodule) hΛ') χ

/-- **The signs of the covers are determined by those of the torus.** If a torus `ℂ ⧸ Λ` is
nondegenerate on all finite covers, then for every full sublattice `Λ' ≤ Λ` the determinant signs of
its normal operator pulled back to `ℂ ⧸ Λ'` are those that `TauCeti.coverTwistSign` prescribes from
the twisted signs of the torus: the sign at `χ` is the product of the signs at the sign characters
of `Λ` that restrict to `χ`. -/
theorem torusTwistSign_eq_coverTwistSign (χ : Λ' →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top χ =
      coverTwistSign (Λ'.addSubgroupOf T.lattice) T.twistSign
        (χ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ').toAddMonoidHom) := by
  have h := TauCeti.torusTwistSign_eq_coverTwistSign (Classical.choice FiniteBundleAtlas.nonempty)
    A' T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusLinearCoeff
    T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusConjCoeff hν' hμ' hΛ' hν'_eq
    hμ'_eq hp hp_top (hT.torusTwistSign_ne_zero hΛ' A' hν' hμ' hν'_eq hμ'_eq hp hp_top χ)
  rwa [T.torusTwistSign_normalOperator] at h

end IsNondegenerateOnCovers

end NormallyFramedTorus

end TauCeti
