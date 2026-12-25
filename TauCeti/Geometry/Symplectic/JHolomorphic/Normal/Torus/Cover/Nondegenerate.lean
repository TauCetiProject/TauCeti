/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
import TauCeti.Algebra.Group.Subgroup.Map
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
  (`TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq`). For framed tori `ℂ ⧸ Λ`
  and `ℂ ⧸ M` with the same image, the normal operators differ by an affine change of variable
  `z ↦ b + a z` with `a M = Λ` and a change of frame `g`
  (`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_range_eq`), and `v ↦ g⁻¹ v (b + a z)`
  carries the twisted solutions on a cover of the first to those on a cover of the second.
* It **does not depend on the metric** of `X` through which the normal operator is defined
  (`TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_congr_riemannianBundle`).
* It **does not depend on the frame**: it says that the normal Cauchy–Riemann operator, pulled back
  to every finite cover `ℂ ⧸ Λ'` of the torus, has no nonzero section in its kernel
  (`TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_isNondegenerateOnFiniteCovers`).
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

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)] in
/-- **Nondegeneracy on all finite covers does not depend on the metric** of `X` through which the
normal Cauchy–Riemann operator is defined. -/
theorem isNondegenerateOnCovers_congr_riemannianBundle [I'.Boundaryless]
    (T : NormallyFramedTorus J hW) (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)) :
    (letI := g; T.IsNondegenerateOnCovers) ↔ (letI := g'; T.IsNondegenerateOnCovers) := by
  obtain ⟨hν, hμ⟩ := T.torusCoeff_congr_riemannianBundle g g' hg hg'
  simp only [isNondegenerateOnCovers_iff, hν, hμ]

variable [I'.Boundaryless] [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **Nondegeneracy on all finite covers without a frame.** A framed torus is nondegenerate on all
finite covers exactly when its normal Cauchy–Riemann operator, on sections of the normal line, is
(`TauCeti.IsNondegenerateOnFiniteCovers`). The sign twists of the first condition are accounted for
by the further covers on which they become trivial. -/
theorem isNondegenerateOnCovers_iff_isNondegenerateOnFiniteCovers (T : NormallyFramedTorus J hW) :
    letI f := T.toSmoothEmbedding
    haveI hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    haveI hdim : finrank ℝ ℂ = finrank ℝ W - finrank ℝ ℂ := by simp [hW]
    haveI hJ := fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
      (T.isPseudoholomorphic.isPseudoholomorphicAt x)
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J hdim hJ).Fiber
    haveI := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
    T.IsNondegenerateOnCovers ↔ IsNondegenerateOnFiniteCovers
      (f.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ (ℂ ⧸ T.lattice)) J hdim hJ) := by
  let f := T.toSmoothEmbedding
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ W - finrank ℝ ℂ := by simp [hW]
  have hJ (x) := SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
    (T.isPseudoholomorphic.isPseudoholomorphicAt x)
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J hdim hJ).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
  rw [isNondegenerateOnCovers_iff, normalOperator_def]
  exact ((SmoothEmbedding.isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f)
    (hn := hn) ℂ ℂ (by simp) hdim T.isPseudoholomorphic).isNondegenerateOnFiniteCovers_iff
      T.frame_ne_zero T.contMDiff_frame).symm

/-- One direction of `TauCeti.NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq`. -/
private theorem IsNondegenerateOnCovers.of_range_eq {T T' : NormallyFramedTorus J hW}
    (hT' : T'.IsNondegenerateOnCovers)
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) : T.IsNondegenerateOnCovers := by
  obtain ⟨a, ha, hΛ, b, g, -, hg, hg₀, hν', hμ'⟩ := T.exists_torusCoeff_eq_of_range_eq T' h
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  intro Λ₁ hΛ₁ h₁ χ
  -- The cover `ℂ ⧸ Λ₁` of `T` corresponds to the cover `ℂ ⧸ Λ₂` of `T'` with `a Λ₂ = Λ₁`.
  let m : ℂ ≃+ ℂ := DistribMulAction.toAddEquiv₀ ℂ a ha
  -- `m` is multiplication by `a` by definition; Mathlib has no lemma for its values.
  have hm (z : ℂ) : m z = a * z := rfl
  let Λ₂ : AddSubgroup ℂ := Λ₁.comap (m : ℂ →+ ℂ)
  have hmem (z : ℂ) : a * z ∈ Λ₁ ↔ z ∈ Λ₂ := by
    rw [AddSubgroup.mem_comap, AddMonoidHom.coe_ofClass, hm]
  let ε : Λ₂ ≃+ Λ₁ := torusDilationLatticeEquiv Λ₁ Λ₂ ha hmem
  have hΛ₂ : Λ₂ ≤ T'.lattice := fun z hz ↦ (hΛ z).1 (hΛ₁ ((hmem z).2 hz))
  have hmap : T'.lattice.map (m : ℂ →+ ℂ) = T.lattice :=
    AddSubgroup.map_equiv_eq_of_forall_mem_iff m fun z ↦ by rw [hm, hΛ]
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
      signTwisted ℝ Λ₂.subtype (χ.comp ε.toAddMonoidHom) := by
    refine mem_signTwisted.2 fun w z ↦ ?_
    have h₃ := mem_signTwisted.1 hvχ (ε w) (b + a * z)
    have h₄ : b + a * z + Λ₁.subtype (ε w) = b + a * (z + Λ₂.subtype w) := by
      rw [AddSubgroup.coe_subtype, AddSubgroup.coe_subtype,
        coe_torusDilationLatticeEquiv_apply, mul_add, add_assoc]
    rw [h₄] at h₃
    rw [Pi.mul_apply, Pi.mul_apply, h₃, Pi.inv_apply, Pi.inv_apply, AddSubgroup.coe_subtype,
      QuotientAddGroup.mk_add_of_mem z (hΛ₂ w.property), AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, Units.smul_def,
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
