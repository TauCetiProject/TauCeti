/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Distribution
public import TauCeti.Topology.VectorBundle.Complex.LinearPart
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Smul

/-!
# The first Chern number of a symplectic distribution on tori

Let `D` be a smooth distribution of rank `k` on a σ-compact Hausdorff manifold `M` modelled on a
finite-dimensional space, and let the two-form `σ` be nondegenerate on every fibre `D x`, so that
`(D, σ|D)` is a smooth symplectic vector bundle. It carries continuous complex structures `J`
compatible with `σ|D` (`TauCeti.SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff`),
and with one of them `D` is a complex vector bundle `J.Fiber`. Its first Chern number on a map
`u` of the torus, read as a map of the square agreeing on opposite edges, is the torus clutching
number of `J.Fiber` along `u` (`TauCeti.torusClutchingNumber`).

This number does not depend on `J`: any two continuous complex structures on `D` tamed by `σ|D`
give the same torus clutching number, whatever their complex model fibres
(`TauCeti.Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_eq_of_tames`). So the
**first Chern number of `(D, σ|D)` on tori** (`TauCeti.SmoothTwoForm.restrictTorusChernNumber`),
defined with a chosen compatible structure, is the torus clutching number for every tame
structure on `D` (`TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber`). It
does not depend on the complex model fibre
(`TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_model`), and it is invariant under
homotopies through maps of the torus
(`TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_homotopy`).

**Symplectic identifications.** Let `f : N → M` be a `C¹` map whose differential identifies every
tangent space `T_y N` with the fibre `D (f y)`, carrying a two-form `σ'` on `N` to `σ`. Then the
first Chern number of `(D, σ|D)` on `f ∘ u` is the torus clutching number of `(TN, K)` on `u` for
every continuous complex structure `K` on `TN` tamed by `σ'`
(`TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber_comp`). For a structure
`J` on `D` compatible with `σ`, the complex-linear part `v ↦ (df v - J (df (K v))) / 2` of the
differential is an isomorphism of complex vector bundles from `(TN, K)` to the pullback of
`(D, J)`. It is injective because `df v = J (df (K v))` would give
`σ'(v, K v) = σ(J (df (K v)), df (K v)) ≤ 0`.

The main example is the vertical tangent bundle `V = ker dp` of the mapping torus of a
symplectomorphism, with the fiber form, on which `σ` is degenerate in the direction of the
suspension vector field but nondegenerate on `V`. Its first Chern number on tori is
`TauCeti.SmoothMappingTorus.verticalTorusChernNumber`. The fibre inclusions `x ↦ [t, x]` are
symplectic identifications, so on a torus in a fibre it is the first Chern number of `M`
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_mk`).

## Main definitions

* `TauCeti.SmoothTwoForm.restrictTorusChernNumber`: the first Chern number of a symplectic
  distribution on a map of the torus.

## Main results

* `TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber`: it is the torus
  clutching number of every complex structure on the distribution tamed by `σ`.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_model`: it does not depend on the complex
  model fibre.
* `TauCeti.SmoothTwoForm.restrictTorusChernNumber_eq_of_homotopy`: it is invariant under
  homotopies through maps of the torus.
* `TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber_comp`: along a map
  whose differential identifies a tangent bundle with the distribution, carrying a two-form to `σ`,
  it is the torus clutching number of every tame complex structure on that tangent bundle.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (complex structures tamed by the form of a symplectic vector
  bundle, and the Chern classes of a symplectic vector bundle).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

/-! ### The complex-linear part of a symplectic identification -/

section Comparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M} (hrange : ∀ y, (mfderiv I' I f y).range = D (f y))

/-- The differential of `f` at `y`, as a linear map into the fibre `D (f y)`. -/
private def diffInto (y : N) : TangentSpace I' y →ₗ[ℝ] D (f y) :=
  (mfderiv I' I f y : TangentSpace I' y →ₗ[ℝ] TangentSpace I (f y)).codRestrict (D (f y))
    fun v ↦ hrange y ▸ LinearMap.mem_range_self _ v

private theorem coe_diffInto (y : N) (v : TangentSpace I' y) :
    (diffInto hrange y v : TangentSpace I (f y)) = mfderiv I' I f y v :=
  (rfl)

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] [FiberBundle (Fin k → ℝ) (fun x ↦ D x)]
  [VectorBundle ℝ (Fin k → ℝ) (fun x ↦ D x)]
  (J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x))
  (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))

/-- The complex-linear part `v ↦ (df v - J (df (K v))) / 2` of the differential of `f`, from the
complex structure `K` on `TN` to the complex structure `J` on `D`. -/
private def complexDiff (y : N) : TangentSpace I' y →ₗ[ℝ] D (f y) :=
  complexLinearPart (K y : TangentSpace I' y →ₗ[ℝ] TangentSpace I' y)
    (J (f y) : D (f y) →ₗ[ℝ] D (f y)) (diffInto hrange y)

private theorem complexDiff_apply (y : N) (v : TangentSpace I' y) :
    complexDiff hrange J K y v =
      (2⁻¹ : ℝ) • (diffInto hrange y v - J (f y) (diffInto hrange y (K y v))) :=
  complexLinearPart_apply _ _ _ v

/-- The complex-linear part of the differential intertwines `K` and `J`. -/
private theorem complexDiff_apply_apply (y : N) (v : TangentSpace I' y) :
    complexDiff hrange J K y (K y v) = J (f y) (complexDiff hrange J K y v) :=
  (isComplexLinear_complexLinearPart (LinearMap.ext fun w ↦ by simp)
    (LinearMap.ext fun w ↦ by simp) _).apply v

variable {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' N}
  (hσf : ∀ y v w, σ.eval₂ (f y) (mfderiv I' I f y v) (mfderiv I' I f y w) = σ'.eval₂ y v w)
  (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))
  (hJ : ∀ x (v : D x), v ≠ 0 → 0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x))

include hσf hK in
/-- The differential of `f` is injective, since `σ'(v, K v) = σ(df v, df (K v))`. -/
private theorem injective_diffInto (y : N) : Function.Injective (diffInto hrange y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra hv₀
  have hpos := hK y v hv₀
  rw [← hσf, ← coe_diffInto hrange, hv, Submodule.coe_zero,
    SmoothBundleForm.eval₂_zero_left] at hpos
  exact lt_irrefl _ hpos

include hσf hK hJ in
/-- The complex-linear part of the differential is injective: if `df v = J (df (K v))`, then
`σ'(v, K v) = -σ(df (K v), J (df (K v))) ≤ 0`. -/
private theorem injective_complexDiff (y : N) : Function.Injective (complexDiff hrange J K y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [complexDiff_apply, smul_eq_zero, sub_eq_zero] at hv
  have hv' := hv.resolve_left (by norm_num)
  by_contra hv₀
  have hpos := hK y v hv₀
  rw [← hσf, ← coe_diffInto hrange, ← coe_diffInto hrange, hv', SmoothBundleForm.eval₂_swap] at hpos
  set b := diffInto hrange y (K y v)
  by_cases hb : b = 0
  · rw [hb, map_zero, Submodule.coe_zero, SmoothBundleForm.eval₂_zero_left, neg_zero] at hpos
    exact lt_irrefl _ hpos
  · linarith [hJ (f y) b hb]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

include hσf hK hJ in
/-- The complex-linear part of the differential is bijective: it is injective, and `df` identifies
the tangent space `T_y N` with the fibre `D (f y)`, so the two have the same dimension. -/
private theorem bijective_complexDiff (y : N) : Function.Bijective (complexDiff hrange J K y) := by
  have : FiniteDimensional ℝ (TangentSpace I' y) := inferInstanceAs (FiniteDimensional ℝ E')
  have hsurj : Function.Surjective (diffInto hrange y) := fun w ↦ by
    obtain ⟨v, hv⟩ : (w : TangentSpace I (f y)) ∈ (mfderiv I' I f y).range := by
      rw [hrange y]
      exact w.property
    exact ⟨v, Subtype.ext hv⟩
  have hdim := (LinearEquiv.ofBijective (diffInto hrange y)
    ⟨injective_diffInto hrange K hσf hK y, hsurj⟩).finrank_eq
  have hinj := injective_complexDiff hrange J K hσf hK hJ y
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

/-- The complex-linear part of the differential, as a real linear isomorphism. -/
private def complexDiffEquiv (y : N) : TangentSpace I' y ≃L[ℝ] D (f y) :=
  haveI : FiniteDimensional ℝ (TangentSpace I' y) := inferInstanceAs (FiniteDimensional ℝ E')
  (LinearEquiv.ofBijective _ (bijective_complexDiff hrange J K hσf hK hJ y)).toContinuousLinearEquiv

private theorem complexDiffEquiv_apply (y : N) (v : TangentSpace I' y) :
    complexDiffEquiv hrange J K hσf hK hJ y v = complexDiff hrange J K y v :=
  (rfl)

/-- The complex-linear part of the differential, as an isomorphism of complex vector spaces from
`T_y N` with the complex structure `K y` to `D (f y)` with the complex structure `J (f y)`. -/
private def complexDiffFiberEquiv (y : N) : K.Fiber y ≃L[ℂ] J.Fiber (f y) where
  toFun v := (J.fiberEquiv (f y)).symm (complexDiffEquiv hrange J K hσf hK hJ y (K.fiberEquiv y v))
  invFun v :=
    (K.fiberEquiv y).symm ((complexDiffEquiv hrange J K hσf hK hJ y).symm (J.fiberEquiv (f y) v))
  map_add' v w := by simp
  map_smul' c v := by
    apply (J.fiberEquiv (f y)).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply,
      Bundle.ContinuousComplexStructure.fiberEquiv_smul, map_add, map_smul,
      complexDiffEquiv_apply, complexDiff_apply_apply]
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := (J.fiberEquiv (f y)).symm.continuous.comp
    ((complexDiffEquiv hrange J K hσf hK hJ y).continuous.comp (K.fiberEquiv y).continuous)
  continuous_invFun := (K.fiberEquiv y).symm.continuous.comp
    ((complexDiffEquiv hrange J K hσf hK hJ y).symm.continuous.comp
      (J.fiberEquiv (f y)).continuous)

private theorem complexDiffFiberEquiv_apply (y : N) (v : K.Fiber y) :
    complexDiffFiberEquiv hrange J K hσf hK hJ y v =
      (J.fiberEquiv (f y)).symm (complexDiff hrange J K y (K.fiberEquiv y v)) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- The complex-linear part of the differential is continuous on total spaces. -/
private theorem continuous_complexDiff (hf : ContMDiff I' I 1 f) :
    Continuous fun q : TangentBundle I' N ↦
      (TotalSpace.mk' (Fin k → ℝ) (f q.proj) (complexDiff hrange J K q.proj q.snd) :
        TotalSpace (Fin k → ℝ) fun x ↦ D x) := by
  -- The differential of `f`, into the subspace topology of the total space of `D`.
  have h₁ : Continuous fun q : TangentBundle I' N ↦
      (TotalSpace.mk' (Fin k → ℝ) (f q.proj) (diffInto hrange q.proj q.snd) :
        TotalSpace (Fin k → ℝ) fun x ↦ D x) :=
    (isEmbedding_totalSpace_subbundle E (Fin k → ℝ) D).continuous_iff.2
      (hf.continuous_tangentMap le_rfl)
  have hKc := (continuous_hom_bundle_iff fun y ↦ K y).1 K.continuous
  have hJc := (continuous_hom_bundle_iff fun x ↦ J x).1 J.continuous
  have h₂ := hJc.comp (h₁.comp hKc)
  have hA : Continuous fun q : TangentBundle I' N ↦
      (TotalSpace.mk' (Fin k → ℝ) (f q.proj) ((2⁻¹ : ℝ) • diffInto hrange q.proj q.snd) :
        TotalSpace (Fin k → ℝ) fun x ↦ D x) :=
    continuous_const.smul_totalSpace h₁
  have hB : Continuous fun q : TangentBundle I' N ↦
      (TotalSpace.mk' (Fin k → ℝ) (f q.proj)
        ((-2⁻¹ : ℝ) • J (f q.proj) (diffInto hrange q.proj (K q.proj q.snd))) :
        TotalSpace (Fin k → ℝ) fun x ↦ D x) :=
    continuous_const.smul_totalSpace h₂
  refine (hA.add_totalSpace ℝ hB).congr fun q ↦ ?_
  rw [complexDiff_apply, smul_sub, sub_eq_add_neg, ← neg_smul]

variable (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ E' = 2 * finrank ℂ G')]

/-- The complex-linear part of the differential is continuous on the total spaces of the complex
vector bundles `K.Fiber` and `J.Fiber`. -/
private theorem continuous_complexDiffFiberEquiv (hf : ContMDiff I' I 1 f) :
    Continuous fun p : TotalSpace G' K.Fiber ↦
      TotalSpace.mk' G (f p.proj) (complexDiffFiberEquiv hrange J K hσf hK hJ p.proj p.snd) :=
  ((J.totalSpaceHomeomorph G).symm.continuous.comp
    ((continuous_complexDiff hrange J K hf).comp (K.totalSpaceHomeomorph G').continuous)).congr
      fun p ↦ by
        rw [Function.comp_apply, Function.comp_apply,
          Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply,
          Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply,
          complexDiffFiberEquiv_apply]

end Comparison

/-! ### The first Chern number on tori -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} (σ : SmoothTwoForm I M)
  (hD : IsContMDiffDistribution I ∞ k D)
  (h : ∀ x, ((σ.bilinFormAt x).restrict (D x)).Nondegenerate)
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [FiniteDimensional ℂ G'] [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G')]

/-- **The first Chern number of a symplectic distribution on a torus.** For a smooth distribution
`D` on whose fibres `σ` is nondegenerate, and a map `u` of the square, the torus clutching number
of `D` along `u`, made a complex vector bundle with model fibre `G` by a continuous complex
structure compatible with `σ|D`. On maps of the torus it is the torus clutching number for every
complex structure tamed by `σ|D` and every model fibre
(`TauCeti.SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber`). -/
def restrictTorusChernNumber (u : C(Fin 2 → unitInterval, M)) : ℤ :=
  letI := hD.fiberBundle
  haveI := hD.vectorBundle
  torusClutchingNumber G
    (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose.Fiber u

/-- **The first Chern number of a symplectic distribution is that of every tame structure.** On a
map `u` of the torus, the first Chern number of `(D, σ|D)` is the torus clutching number of
`J.Fiber` for every continuous complex structure `J` on `D` tamed by `σ` on every fibre, with any
complex model fibre `G'`. -/
theorem torusClutchingNumber_eq_restrictTorusChernNumber (u : C(Fin 2 → unitInterval, M))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    letI := hD.fiberBundle
    haveI := hD.vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x),
      (∀ x, (σ.restrictSymplecticForm x (D x) (h x)).Tames (J.almostComplexStructureAt x)) →
        torusClutchingNumber G' J.Fiber u = σ.restrictTorusChernNumber hD h G u := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  intro J hJ
  have hJ₀ := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose_spec.1
  exact Bundle.ContinuousComplexStructure.torusClutchingNumber_fiber_eq_of_tames G G'
    (fun x ↦ σ.restrictSymplecticForm x (D x) (h x)) (fun x ↦ (hJ₀ x).tames) hJ u hR hT

/-- **The first Chern number of a symplectic distribution does not depend on the model fibre.** On
a map of the torus, the first Chern number of `(D, σ|D)` is the same for any two complex model
fibres `G` and `G'`. -/
theorem restrictTorusChernNumber_eq_of_model (u : C(Fin 2 → unitInterval, M))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    σ.restrictTorusChernNumber hD h G' u = σ.restrictTorusChernNumber hD h G u :=
  σ.torusClutchingNumber_eq_restrictTorusChernNumber hD h G G' u hR hT _
    fun x ↦ ((σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose_spec.1 x).tames

/-- **Homotopy invariance.** If `H` is a homotopy through maps of the torus, its ends `H (0, ·)`
and `H (1, ·)` have the same first Chern number of `(D, σ|D)`. -/
theorem restrictTorusChernNumber_eq_of_homotopy (H : C(unitInterval × (Fin 2 → unitInterval), M))
    (hR : ∀ r t, H (r, ![1, t]) = H (r, ![0, t])) (hT : ∀ r s, H (r, ![s, 1]) = H (r, ![s, 0])) :
    σ.restrictTorusChernNumber hD h G (H.curry 0) = σ.restrictTorusChernNumber hD h G (H.curry 1) :=
  letI := hD.fiberBundle
  haveI := hD.vectorBundle
  torusClutchingNumber_eq_of_homotopy H hR hT

/-! ### Comparison along a map identifying a tangent bundle with the distribution -/

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- **The first Chern number of a symplectic distribution along a symplectic identification.** Let
`f : N → M` be a `C¹` map whose differential at every point `y` has range the fibre `D (f y)` and
carries a two-form `σ'` on `N` to `σ`, and let `K` be a continuous complex structure on `TN` tamed
by `σ'`. Then on every map `u` of the torus into `N`, the torus clutching number of `(TN, K)` is
the first Chern number of `(D, σ|D)` on `f ∘ u`. -/
theorem torusClutchingNumber_eq_restrictTorusChernNumber_comp {f : N → M}
    (hf : ContMDiff I' I 1 f) (hrange : ∀ y, (mfderiv I' I f y).range = D (f y))
    {σ' : SmoothTwoForm I' N}
    (hσf : ∀ y v w, σ.eval₂ (f y) (mfderiv I' I f y v) (mfderiv I' I f y w) = σ'.eval₂ y v w)
    (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))
    (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))
    (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, N)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G' K.Fiber u =
      σ.restrictTorusChernNumber hD h G ((⟨f, hf.continuous⟩ : C(N, M)).comp u) := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  obtain ⟨hJ₀, -⟩ := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose_spec
  set J := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose
  have hJ : ∀ x (v : D x), v ≠ 0 →
      0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x) := fun x v hv ↦ by
    simpa using (hJ₀ x).tames v hv
  -- The complex-linear part `v ↦ (df v - J (df (K v))) / 2` of the differential is an isomorphism
  -- of complex vector bundles from `(TN, K)` to the pullback of `(D, J)`.
  exact (torusClutchingNumber_map_of_continuousLinearEquiv ⟨f, hf.continuous⟩
    (complexDiffFiberEquiv hrange J K hσf hK hJ)
    (continuous_complexDiffFiberEquiv hrange J K hσf hK hJ G G' hf) u hR hT).symm

end TauCeti.SmoothTwoForm
