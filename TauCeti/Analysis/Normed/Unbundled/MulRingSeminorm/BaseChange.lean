/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField

import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.Algebra.Field

/-!
# Multiplicative seminorms over a point of the base and base change to its residue field

Let `k` be a commutative ring, `A` a commutative `k`-algebra and `K` a complete normed field
which is a `k`-algebra in which the quotients `algebraMap k K a / algebraMap k K b` are dense.
Then `K` is the completed residue field of the multiplicative seminorm `c ↦ ‖algebraMap k K c‖`
on `k` (`MulRingSeminorm.residueFieldEquivOfDenseRange`); the main example is `K = ℋ(v)` for a
point `v` of the Berkovich spectrum of `k`, where the density is
`MulRingSeminorm.denseRange_residueMap_div`, but `ℝ` or `ℚ_[p]` over `ℤ`, or the prime field
`𝔽_p` with the trivial norm over `ℤ`, are also allowed.

This file shows that the multiplicative seminorms `y` on `A` lying over this seminorm,
`y (algebraMap k A c) = ‖algebraMap k K c‖`, are the same as the multiplicative seminorms `z` on
the base change `K ⊗[k] A` that restrict to the norm of `K`:

* `MulRingSeminorm.baseChangeEquiv`: the bijection. A seminorm `z` on `K ⊗[k] A` goes to its
  restriction `a ↦ z (1 ⊗ₜ a)` (`MulRingSeminorm.baseChangeEquiv_symm_apply`), and a seminorm
  `y` on `A` extends to `K ⊗[k] A` with `h ⊗ₜ a ↦ ‖h‖ * y a`
  (`MulRingSeminorm.baseChangeEquiv_apply_tmul`).
* `MulRingSeminorm.continuous_baseChangeEquiv_apply`,
  `MulRingSeminorm.continuous_baseChangeEquiv_symm_apply`: both directions are continuous for
  pointwise convergence. If the values of a family of seminorms `y` at each `a : A` vary
  continuously, so do the values of their extensions at each `t : K ⊗[k] A`, and conversely for
  restrictions.
* `MulRingSeminorm.includeRightResidueFieldEquiv`: the completed residue fields agree. For a
  seminorm `z` on `K ⊗[k] A` restricting to the norm of `K` and to `y` on `A`, the map
  `a ↦ 1 ⊗ₜ a` induces an isometric isomorphism `ℋ(y) ≃+* ℋ(z)`.
* `MulRingSeminorm.residueFieldBaseChangeEquiv`: the case `K = ℋ(p)` of a multiplicative seminorm
  `p` on `k`, for the seminorms `y` on `A` with `y (algebraMap k A c) = p c`. Its statement uses the
  `k`-algebra structure on `ℋ(p)` scoped to `MulRingSeminorm` (`open scoped MulRingSeminorm`).

For an affine chart `U = Spec A` over `k`, whose analytification has the multiplicative seminorms
on `A` as points, this says that the points lying over a point `v` of `M(k)` are the points of
the analytification of `Spec (ℋ(v) ⊗[k] A)` over the complete field `ℋ(v)`, that is the
seminorms on `ℋ(v) ⊗[k] A` restricting to the norm of `ℋ(v)`. In particular, over `ℤ`, the
seminorms on `A` lying over the usual absolute value are those of `ℝ ⊗[ℤ] A` restricting to the
absolute value of `ℝ`, and those lying over the trivial absolute value of `𝔽_p` are those of
`𝔽_p ⊗[ℤ] A` restricting to the trivial absolute value of `𝔽_p`.

## Implementation notes

The extension of `y` is the norm of the evaluation `K ⊗[k] A → ℋ(y)`, `h ⊗ₜ a ↦ h * a(y)`,
where `K` embeds in `ℋ(y)` as the closure of the image of `k`. It is the only extension: for any
`z`, the completed residue field `ℋ(z)` contains `ℋ(y)` for the restriction `y` of `z`, and the
image of `K` in `ℋ(z)` lies in `ℋ(y)` because it is the closure of the image of `k`.

## References

* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.1, where the
  fibres of the analytification over the points of `M(k)` are described.
* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.5, for analytic spaces over a Banach
  ring.
-/

public section

open Filter Topology TensorProduct

namespace MulRingSeminorm

variable {k K A : Type*} [CommRing k] [NormedField K] [Algebra k K] [CommRing A] [Algebra k A]

/-! ### The base field as a completed residue field -/

variable (K) in
/-- The multiplicative seminorm `c ↦ ‖algebraMap k K c‖` on `k`. -/
private noncomputable abbrev baseSeminorm : MulRingSeminorm k :=
  comp (NormedField.toMulRingNorm K).toMulRingSeminorm (algebraMap k K)

private theorem baseSeminorm_apply (c : k) : baseSeminorm K c = ‖algebraMap k K c‖ := by
  simp

variable [CompleteSpace K]
  (hK : DenseRange fun c : k × k ↦ algebraMap k K c.1 / algebraMap k K c.2)

/-- If the quotients of the image of `k` are dense in `K`, then `K` is the completed residue
field of `baseSeminorm K`. -/
private noncomputable abbrev residueFieldEquiv : (baseSeminorm (k := k) K).ResidueField ≃+* K :=
  (baseSeminorm K).residueFieldEquivOfDenseRange (φ := algebraMap k K)
    (fun c ↦ (baseSeminorm_apply c).symm) hK

/-! ### Extending a seminorm on `A` to `K ⊗[k] A` -/

section Extend

variable (y : MulRingSeminorm A) (hy : ∀ c, y (algebraMap k A c) = ‖algebraMap k K c‖)

/-- The isometric embedding of `K` in the completed residue field `ℋ(y)`, extending `k → A`. -/
private noncomputable def baseToResidueField : K →+* y.ResidueField :=
  (residueFieldMap (algebraMap k A) (q := y) (p := baseSeminorm K)
    fun c ↦ (hy c).trans (baseSeminorm_apply c).symm).comp
    (residueFieldEquiv hK).symm.toRingHom

private theorem baseToResidueField_algebraMap (c : k) :
    baseToResidueField hK y hy (algebraMap k K c) = y.residueMap (algebraMap k A c) := by
  simp [baseToResidueField]

private theorem norm_baseToResidueField (h : K) : ‖baseToResidueField hK y hy h‖ = ‖h‖ := by
  simp [baseToResidueField]

/-- The evaluation `K ⊗[k] A → ℋ(y)`, `h ⊗ₜ a ↦ h * a(y)`. -/
private noncomputable def tensorToResidueField : K ⊗[k] A →+* y.ResidueField :=
  letI : Algebra k y.ResidueField := (y.residueMap.comp (algebraMap k A)).toAlgebra
  (Algebra.TensorProduct.lift (R := k) (S := k)
    { baseToResidueField hK y hy with
      commutes' := baseToResidueField_algebraMap hK y hy }
    { y.residueMap with commutes' := fun _ ↦ (rfl) }
    fun _ _ ↦ Commute.all _ _).toRingHom

private theorem tensorToResidueField_tmul (h : K) (a : A) :
    tensorToResidueField hK y hy (h ⊗ₜ a) = baseToResidueField hK y hy h * y.residueMap a := by
  simp [tensorToResidueField, Algebra.TensorProduct.lift_tmul]

/-- The extension of `y` to `K ⊗[k] A`: the norm of the evaluation in `ℋ(y)`. -/
private noncomputable def extend : MulRingSeminorm (K ⊗[k] A) :=
  comp (NormedField.toMulRingNorm y.ResidueField).toMulRingSeminorm
    (tensorToResidueField hK y hy)

private theorem extend_apply (t : K ⊗[k] A) :
    extend hK y hy t = ‖tensorToResidueField hK y hy t‖ := by
  simp [extend]

private theorem extend_tmul (h : K) (a : A) : extend hK y hy (h ⊗ₜ a) = ‖h‖ * y a := by
  rw [extend_apply, tensorToResidueField_tmul, norm_mul, norm_baseToResidueField,
    norm_residueMap]

private theorem extend_smul (c : k) (t : K ⊗[k] A) :
    extend hK y hy (c • t) = ‖algebraMap k K c‖ * extend hK y hy t := by
  simp [Algebra.smul_def, extend_tmul]

end Extend

omit [CompleteSpace K] in
/-- Restricting a seminorm on `K ⊗[k] A` that restricts to the norm on `K` to `A` gives a seminorm
over `c ↦ ‖algebraMap k K c‖`. -/
private theorem comp_includeRight_algebraMap (z : MulRingSeminorm (K ⊗[k] A))
    (hz : ∀ h, z (h ⊗ₜ 1) = ‖h‖) (c : k) :
    z.comp (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom (algebraMap k A c) =
      ‖algebraMap k K c‖ := by
  simp [hz]

/-- A seminorm on `K ⊗[k] A` restricting to the norm on `K` is the extension of its restriction
to `A`. -/
private theorem extend_comp_includeRight (z : MulRingSeminorm (K ⊗[k] A))
    (hz : ∀ h, z (h ⊗ₜ 1) = ‖h‖) :
    extend hK (z.comp Algebra.TensorProduct.includeRight.toRingHom)
      (comp_includeRight_algebraMap z hz) = z := by
  set y := z.comp (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A)).toRingHom
  have hy : ∀ c, y (algebraMap k A c) = ‖algebraMap k K c‖ := comp_includeRight_algebraMap z hz
  -- `ℋ(y)` embeds isometrically in `ℋ(z)`, and this embedding carries the evaluation of
  -- `K ⊗[k] A` in `ℋ(y)` to its evaluation `z.residueMap` in `ℋ(z)`.
  set ι := residueFieldMap (q := z) (Algebra.TensorProduct.includeRight (R := k) (A := K)
    (B := A)).toRingHom fun _ ↦ (comp_apply _ _ _).symm
  have hzK : Isometry (z.residueMap.comp Algebra.TensorProduct.includeLeftRingHom) :=
    AddMonoidHomClass.isometry_of_norm _ fun h ↦ by simpa using hz h
  have hyK : Isometry (ι.comp (baseToResidueField hK y hy)) :=
    (isometry_residueFieldMap _ _).comp <|
      AddMonoidHomClass.isometry_of_norm _ (norm_baseToResidueField hK y hy)
  have hι (a : A) : ι (y.residueMap a) = z.residueMap (1 ⊗ₜ a) := by
    rw [residueFieldMap_residueMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
  have key : ι.comp (tensorToResidueField hK y hy) = z.residueMap := by
    refine Algebra.TensorProduct.ringHom_ext ?_ ?_
    · have := RingHom.ext_of_denseRange_div hK hyK.continuous hzK.continuous fun c ↦ by
        simp only [RingHom.comp_apply, baseToResidueField_algebraMap, hι]
        simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]
      ext h
      simpa only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
        tensorToResidueField_tmul, map_one, mul_one] using congr($this h)
    · ext a
      refine (congrArg ι (tensorToResidueField_tmul hK y hy 1 a)).trans ?_
      rw [map_one, one_mul, hι]
      simp
  ext t
  rw [extend_apply, ← norm_residueFieldMap (q := z) _ (fun _ ↦ (comp_apply _ _ _).symm),
    ← RingHom.comp_apply, key, norm_residueMap]

/-! ### The bijection and its continuity -/

/-- **Seminorms over a point of the base and base change to its residue field.** If `K` is a
complete normed `k`-algebra in which the quotients of the image of `k` are dense, then the
multiplicative seminorms `y` on `A` with `y (algebraMap k A c) = ‖algebraMap k K c‖` correspond
bijectively to the multiplicative seminorms on `K ⊗[k] A` restricting to the norm of `K`. The
seminorm `y` goes to its unique extension, with `h ⊗ₜ a ↦ ‖h‖ * y a`
(`MulRingSeminorm.baseChangeEquiv_apply_tmul`), and the inverse restricts along
`a ↦ 1 ⊗ₜ a` (`MulRingSeminorm.baseChangeEquiv_symm_apply`). -/
noncomputable def baseChangeEquiv :
    {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = ‖algebraMap k K c‖} ≃
      {z : MulRingSeminorm (K ⊗[k] A) // ∀ h, z (h ⊗ₜ 1) = ‖h‖} where
  toFun y := ⟨extend hK y.val y.property, fun h ↦ by rw [extend_tmul, map_one, mul_one]⟩
  invFun z := ⟨z.val.comp Algebra.TensorProduct.includeRight.toRingHom,
    comp_includeRight_algebraMap z.val z.property⟩
  left_inv y := Subtype.ext <| ext fun a ↦ by
    simp [extend_tmul]
  right_inv z := Subtype.ext <| extend_comp_includeRight hK z.val z.property

/-- The extension of `y` to `K ⊗[k] A` takes the value `‖h‖ * y a` at `h ⊗ₜ a`. -/
@[simp]
theorem baseChangeEquiv_apply_tmul
    (y : {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = ‖algebraMap k K c‖})
    (h : K) (a : A) :
    (baseChangeEquiv hK y : MulRingSeminorm (K ⊗[k] A)) (h ⊗ₜ a) =
      ‖h‖ * (y : MulRingSeminorm A) a :=
  extend_tmul hK y.val y.property h a

/-- The inverse of `MulRingSeminorm.baseChangeEquiv` restricts a seminorm along `a ↦ 1 ⊗ₜ a`. -/
@[simp]
theorem baseChangeEquiv_symm_apply
    (z : {z : MulRingSeminorm (K ⊗[k] A) // ∀ h, z (h ⊗ₜ 1) = ‖h‖})
    (a : A) :
    ((baseChangeEquiv hK).symm z : MulRingSeminorm A) a =
      (z : MulRingSeminorm (K ⊗[k] A)) (1 ⊗ₜ a) := by
  simp [baseChangeEquiv]

omit [CompleteSpace K] in
/-- The elements of `K ⊗[k] A` that become elements of `A` after multiplication by an element of
`k` that does not vanish in `K`. The extension of a seminorm `y` is a multiple of `y` on them. -/
private def IsFraction (t : K ⊗[k] A) : Prop :=
  ∃ c : k, algebraMap k K c ≠ 0 ∧ ∃ s : A, c • t = 1 ⊗ₜ s

omit [CompleteSpace K] in
private theorem isFraction_zero : IsFraction (0 : K ⊗[k] A) :=
  ⟨1, by simp, 0, by simp⟩

omit [CompleteSpace K] in
private theorem IsFraction.add {t t' : K ⊗[k] A} (ht : IsFraction t) (ht' : IsFraction t') :
    IsFraction (t + t') := by
  obtain ⟨c, hc, s, hs⟩ := ht
  obtain ⟨c', hc', s', hs'⟩ := ht'
  refine ⟨c * c', by simpa using mul_ne_zero hc hc', c' • s + c • s', ?_⟩
  rw [tmul_add, tmul_smul, tmul_smul]
  linear_combination (norm := module) c' • hs + c • hs'

omit [CompleteSpace K] in
private theorem isFraction_div_tmul (b c : k) (a : A) :
    IsFraction ((algebraMap k K b / algebraMap k K c) ⊗ₜ[k] a) := by
  by_cases hc : algebraMap k K c = 0
  · simpa [hc] using isFraction_zero
  refine ⟨c, hc, b • a, ?_⟩
  rw [smul_tmul', Algebra.smul_def, mul_div_cancel₀ _ hc]
  simp [Algebra.algebraMap_eq_smul_one, smul_tmul]

/-- On an element `t` with `c • t = 1 ⊗ₜ s`, the extension of `y` is `y s / ‖algebraMap k K c‖`;
in particular it depends continuously on `y`. -/
private theorem continuous_extend_of_isFraction {Z : Type*} [TopologicalSpace Z]
    {f : Z → {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = ‖algebraMap k K c‖}}
    (hf : ∀ a, Continuous fun z ↦ (f z : MulRingSeminorm A) a) {t : K ⊗[k] A}
    (ht : IsFraction t) : Continuous fun z ↦ extend hK (f z).val (f z).property t := by
  obtain ⟨c, hc, s, hs⟩ := ht
  have heq : ∀ z, extend hK (f z).val (f z).property t =
      (f z : MulRingSeminorm A) s / ‖algebraMap k K c‖ :=
    fun z ↦ by
      rw [eq_div_iff (norm_ne_zero_iff.mpr hc), mul_comm, ← extend_smul, hs, extend_tmul, norm_one,
        one_mul]
  simp_rw [heq]
  exact (hf s).div_const _

/-- Every element of `K ⊗[k] A` is locally uniformly approximated, for the extensions of the
seminorms `f z`, by elements on which these extensions depend continuously. -/
private theorem exists_isFraction_approx {Z : Type*} [TopologicalSpace Z]
    {f : Z → {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = ‖algebraMap k K c‖}}
    (hf : ∀ a, Continuous fun z ↦ (f z : MulRingSeminorm A) a) (t : K ⊗[k] A) (z₀ : Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 z₀, ∃ t', IsFraction t' ∧ ∀ z ∈ U, extend hK (f z).val (f z).property (t - t') < ε := by
  induction t using TensorProduct.inductionOn generalizing ε with
  | tmul h a =>
    set M := (f z₀ : MulRingSeminorm A) a + 1
    have hM : 0 < M := by positivity
    obtain ⟨⟨b, c⟩, hbc⟩ := Metric.denseRange_iff.mp hK h (ε / M) (div_pos hε hM)
    refine ⟨{z | (f z : MulRingSeminorm A) a < M}, (isOpen_lt (hf a) continuous_const).mem_nhds
      (lt_add_one _), _, isFraction_div_tmul b c a, fun z hz ↦ ?_⟩
    rw [← sub_tmul, extend_tmul, ← dist_eq_norm]
    calc dist h _ * (f z : MulRingSeminorm A) a ≤ dist h _ * M :=
          mul_le_mul_of_nonneg_left hz.out.le dist_nonneg
      _ < ε / M * M := mul_lt_mul_of_pos_right hbc hM
      _ = ε := div_mul_cancel₀ ε hM.ne'
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨U₁, hU₁, t₁', ht₁', hU₁t⟩ := h₁ (half_pos hε)
    obtain ⟨U₂, hU₂, t₂', ht₂', hU₂t⟩ := h₂ (half_pos hε)
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, t₁' + t₂', ht₁'.add ht₂', fun z hz ↦ ?_⟩
    calc extend hK (f z).val (f z).property (t₁ + t₂ - (t₁' + t₂'))
        ≤ extend hK (f z).val (f z).property (t₁ - t₁') +
            extend hK (f z).val (f z).property (t₂ - t₂') := by
          rw [add_sub_add_comm]
          exact map_add_le_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hU₁t z hz.1) (hU₂t z hz.2)
      _ = ε := add_halves ε

/-- **Continuity of the base change of seminorms.** The extension of `y` to `K ⊗[k] A` depends
continuously on `y` for the topologies of pointwise convergence: if `z ↦ f z` is a family of
seminorms over `c ↦ ‖algebraMap k K c‖` whose values at each `a : A` vary continuously, then so
do the values of their extensions at each `t : K ⊗[k] A`. The inverse direction is
`MulRingSeminorm.continuous_baseChangeEquiv_symm_apply`. -/
theorem continuous_baseChangeEquiv_apply {Z : Type*} [TopologicalSpace Z]
    {f : Z → {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = ‖algebraMap k K c‖}}
    (hf : ∀ a, Continuous fun z ↦ (f z : MulRingSeminorm A) a) (t : K ⊗[k] A) :
    Continuous fun z ↦ (baseChangeEquiv hK (f z) : MulRingSeminorm (K ⊗[k] A)) t := by
  refine continuous_of_locally_uniform_approx_of_continuousAt fun z₀ u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨U, hU, t', ht', hUt⟩ := exists_isFraction_approx hK hf t z₀ hε
  refine ⟨U, hU, _, (continuous_extend_of_isFraction hK hf ht').continuousAt, fun z hz ↦ hεu ?_⟩
  exact (abs_sub_map_le_sub _ t t').trans_lt (hUt z hz)

/-- **Continuity of restriction of seminorms.** The restriction of `z` to `A` depends continuously
on `z` for the topologies of pointwise convergence: if `w ↦ g w` is a family of seminorms on
`K ⊗[k] A` restricting to the norm of `K` whose values at each `t : K ⊗[k] A` vary continuously,
then so do the values of their restrictions at each `a : A`. -/
theorem continuous_baseChangeEquiv_symm_apply {Z : Type*} [TopologicalSpace Z]
    {g : Z → {z : MulRingSeminorm (K ⊗[k] A) // ∀ h, z (h ⊗ₜ 1) = ‖h‖}}
    (hg : ∀ t, Continuous fun w ↦ (g w : MulRingSeminorm (K ⊗[k] A)) t) (a : A) :
    Continuous fun w ↦ ((baseChangeEquiv hK).symm (g w) : MulRingSeminorm A) a := by
  simpa only [baseChangeEquiv_symm_apply] using hg (1 ⊗ₜ a)

/-! ### Completed residue fields along base change -/

omit [CompleteSpace K] in
include hK in
/-- The isometric embedding `ℋ(y) → ℋ(z)` induced by `a ↦ 1 ⊗ₜ a` is onto. Its range is a closed
subfield containing the values of `1 ⊗ₜ a` for `a : A`, and those of `h ⊗ₜ 1` for `h : K` because
the quotients of the image of `k` are dense in `K`. So it contains the values of all elements of
`K ⊗[k] A` and their quotients, which are dense in `ℋ(z)`. -/
private theorem surjective_residueFieldMap_includeRight (y : MulRingSeminorm A)
    (z : MulRingSeminorm (K ⊗[k] A)) (hz : ∀ h, z (h ⊗ₜ 1) = ‖h‖)
    (hzy : ∀ a, z (1 ⊗ₜ a) = y a) :
    Function.Surjective (residueFieldMap (q := z)
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A)).toRingHom hzy) := by
  set ι := residueFieldMap (q := z)
    (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A)).toRingHom hzy
  have hclosed : IsClosed (ι.fieldRange : Set z.ResidueField) := by
    rw [RingHom.coe_fieldRange]
    exact (isometry_residueFieldMap _ _).isClosedEmbedding.isClosed_range
  have hright (a : A) : z.residueMap (1 ⊗ₜ a) ∈ ι.fieldRange :=
    ⟨_, residueFieldMap_residueMap _ _ a⟩
  -- `h ↦ h ⊗ₜ 1` followed by evaluation at `z` is an isometric ring homomorphism on `K`.
  set ψ := z.residueMap.comp (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := K) (B := A))
  have hψ : Continuous ψ :=
    (AddMonoidHomClass.isometry_of_norm ψ fun h ↦ by simpa [ψ] using hz h).continuous
  have hleft (h : K) : ψ h ∈ ι.fieldRange := by
    have hsub : Set.range (fun c : k × k ↦ algebraMap k K c.1 / algebraMap k K c.2) ⊆
        ψ ⁻¹' ι.fieldRange := by
      rintro _ ⟨⟨b, c⟩, rfl⟩
      have hb (b : k) : ψ (algebraMap k K b) = z.residueMap (1 ⊗ₜ algebraMap k A b) := by
        simp [ψ, Algebra.TensorProduct.tmul_one_eq_one_tmul]
      simpa only [Set.mem_preimage, map_div₀, hb, SetLike.mem_coe] using
        div_mem (hright _) (hright _)
    have := closure_minimal hsub (hclosed.preimage hψ)
    rw [DenseRange.closure_range hK] at this
    exact this (Set.mem_univ h)
  have hmem (t : K ⊗[k] A) : z.residueMap t ∈ ι.fieldRange := by
    induction t using TensorProduct.inductionOn with
    | tmul h a =>
      have hmul : h ⊗ₜ[k] a = (h ⊗ₜ 1) * (1 ⊗ₜ a) := by simp
      rw [hmul, map_mul]
      exact mul_mem (hleft h) (hright a)
    | add t t' ht ht' => simpa only [map_add] using add_mem ht ht'
  have hsub : Set.range (fun c : _ × _ ↦ z.residueMap c.1 / z.residueMap c.2) ⊆ ι.fieldRange := by
    rintro _ ⟨⟨t, t'⟩, rfl⟩
    exact div_mem (hmem t) (hmem t')
  have := closure_minimal hsub hclosed
  rw [z.denseRange_residueMap_div.closure_range] at this
  exact fun w ↦ RingHom.mem_fieldRange.mp (this (Set.mem_univ w))

omit [CompleteSpace K] in
/-- **Completed residue fields along base change.** Let `K` be a normed `k`-algebra in which the
quotients of the image of `k` are dense, and `z` a multiplicative seminorm on `K ⊗[k] A`
restricting to the norm of `K` and to `y` along `a ↦ 1 ⊗ₜ a`. Then `a ↦ 1 ⊗ₜ a` induces an
isometric (`MulRingSeminorm.norm_includeRightResidueFieldEquiv`) isomorphism `ℋ(y) ≃+* ℋ(z)` of
completed residue fields. For instance `z` is the extension `MulRingSeminorm.baseChangeEquiv` of
`y`. -/
noncomputable def includeRightResidueFieldEquiv (y : MulRingSeminorm A)
    (z : MulRingSeminorm (K ⊗[k] A)) (hz : ∀ h, z (h ⊗ₜ 1) = ‖h‖)
    (hzy : ∀ a, z (1 ⊗ₜ a) = y a) : y.ResidueField ≃+* z.ResidueField :=
  RingEquiv.ofBijective _
    ⟨RingHom.injective _, surjective_residueFieldMap_includeRight hK y z hz hzy⟩

omit [CompleteSpace K] in
/-- The identification of completed residue fields sends the value of `a` at `y` to the value
of `1 ⊗ₜ a` at `z`. -/
@[simp]
theorem includeRightResidueFieldEquiv_residueMap (y : MulRingSeminorm A)
    (z : MulRingSeminorm (K ⊗[k] A)) (hz : ∀ h, z (h ⊗ₜ 1) = ‖h‖)
    (hzy : ∀ a, z (1 ⊗ₜ a) = y a) (a : A) :
    includeRightResidueFieldEquiv hK y z hz hzy (y.residueMap a) = z.residueMap (1 ⊗ₜ a) :=
  residueFieldMap_residueMap _ _ a

omit [CompleteSpace K] in
/-- The identification of completed residue fields along base change is isometric. -/
@[simp]
theorem norm_includeRightResidueFieldEquiv (y : MulRingSeminorm A)
    (z : MulRingSeminorm (K ⊗[k] A)) (hz : ∀ h, z (h ⊗ₜ 1) = ‖h‖)
    (hzy : ∀ a, z (1 ⊗ₜ a) = y a) (w : y.ResidueField) :
    ‖includeRightResidueFieldEquiv hK y z hz hzy w‖ = ‖w‖ :=
  norm_residueFieldMap _ _ w

/-! ### Base change to the completed residue field -/

section ResidueField

variable (p : MulRingSeminorm k)

/-- **The fibre over a point of the base.** For a multiplicative seminorm `p` on `k`, the
multiplicative seminorms on `A` lying over `p` correspond bijectively to the multiplicative
seminorms on `p.ResidueField ⊗[k] A` restricting to the norm of the completed residue field
`ℋ(p)`, a `k`-algebra through the scoped instance of `MulRingSeminorm`. This is
`MulRingSeminorm.baseChangeEquiv` for `K = ℋ(p)`, whose density hypothesis is
`MulRingSeminorm.denseRange_algebraMap_residueField_div`. -/
noncomputable def residueFieldBaseChangeEquiv :
    {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = p c} ≃
      {z : MulRingSeminorm (p.ResidueField ⊗[k] A) // ∀ h, z (h ⊗ₜ 1) = ‖h‖} :=
  (Equiv.subtypeEquivRight fun _ ↦ by simp).trans
    (baseChangeEquiv p.denseRange_algebraMap_residueField_div)

/-- The extension of `y` to `p.ResidueField ⊗[k] A` takes the value `‖h‖ * y a` at `h ⊗ₜ a`. -/
@[simp]
theorem residueFieldBaseChangeEquiv_apply_tmul
    (y : {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = p c}) (h : p.ResidueField)
    (a : A) :
    (residueFieldBaseChangeEquiv p y : MulRingSeminorm (p.ResidueField ⊗[k] A)) (h ⊗ₜ a) =
      ‖h‖ * (y : MulRingSeminorm A) a :=
  baseChangeEquiv_apply_tmul p.denseRange_algebraMap_residueField_div _ h a

/-- The inverse of `MulRingSeminorm.residueFieldBaseChangeEquiv` restricts a seminorm along
`a ↦ 1 ⊗ₜ a`. -/
@[simp]
theorem residueFieldBaseChangeEquiv_symm_apply
    (z : {z : MulRingSeminorm (p.ResidueField ⊗[k] A) // ∀ h, z (h ⊗ₜ 1) = ‖h‖}) (a : A) :
    ((residueFieldBaseChangeEquiv p).symm z : MulRingSeminorm A) a =
      (z : MulRingSeminorm (p.ResidueField ⊗[k] A)) (1 ⊗ₜ a) :=
  baseChangeEquiv_symm_apply p.denseRange_algebraMap_residueField_div z a

/-- The extension of seminorms over `p` to `p.ResidueField ⊗[k] A` is continuous for pointwise
convergence; this is `MulRingSeminorm.continuous_baseChangeEquiv_apply` for `K = ℋ(p)`. -/
theorem continuous_residueFieldBaseChangeEquiv_apply {Z : Type*} [TopologicalSpace Z]
    {f : Z → {y : MulRingSeminorm A // ∀ c, y (algebraMap k A c) = p c}}
    (hf : ∀ a, Continuous fun w ↦ (f w : MulRingSeminorm A) a) (t : p.ResidueField ⊗[k] A) :
    Continuous fun w ↦
      (residueFieldBaseChangeEquiv p (f w) : MulRingSeminorm (p.ResidueField ⊗[k] A)) t :=
  continuous_baseChangeEquiv_apply p.denseRange_algebraMap_residueField_div hf t

/-- The restriction of seminorms on `p.ResidueField ⊗[k] A` to `A` is continuous for pointwise
convergence; this is `MulRingSeminorm.continuous_baseChangeEquiv_symm_apply` for `K = ℋ(p)`. -/
theorem continuous_residueFieldBaseChangeEquiv_symm_apply {Z : Type*} [TopologicalSpace Z]
    {g : Z → {z : MulRingSeminorm (p.ResidueField ⊗[k] A) // ∀ h, z (h ⊗ₜ 1) = ‖h‖}}
    (hg : ∀ t, Continuous fun w ↦ (g w : MulRingSeminorm (p.ResidueField ⊗[k] A)) t) (a : A) :
    Continuous fun w ↦ ((residueFieldBaseChangeEquiv p).symm (g w) : MulRingSeminorm A) a := by
  simpa only [residueFieldBaseChangeEquiv_symm_apply] using hg (1 ⊗ₜ a)

end ResidueField

end MulRingSeminorm
