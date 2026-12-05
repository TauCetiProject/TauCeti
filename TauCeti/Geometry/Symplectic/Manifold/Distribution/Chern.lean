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

**Symplectic projections.** In the other direction, let `g : M → N` be a `C¹` map whose
differential identifies every fibre `D x` with the tangent space `T_(g x) N`, carrying `σ` on `D` to
a two-form `σ'` on `N`. Then the first Chern number of `(D, σ|D)` on `u` is the torus clutching
number of `(TN, K)` on `g ∘ u` for every continuous complex structure `K` on `TN` tamed by `σ'`
(`TauCeti.SmoothTwoForm.torusClutchingNumber_comp_eq_restrictTorusChernNumber`), through the
complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential on `D`.

The main example is the vertical tangent bundle `V = ker dp` of the mapping torus of a
symplectomorphism, with the fiber form, on which `σ` is degenerate in the direction of the
suspension vector field but nondegenerate on `V`. Its first Chern number on tori is
`TauCeti.SmoothMappingTorus.verticalTorusChernNumber`. The fibre inclusions `x ↦ [t, x]` are
symplectic identifications, so on a torus in a fibre it is the first Chern number of `M`
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_mk`). For the mapping torus of the
identity, the projection `[t, x] ↦ x` is a symplectic projection, so on every torus the vertical
Chern number is the first Chern number of `M` on its projection
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_refl`).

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
* `TauCeti.SmoothTwoForm.torusClutchingNumber_comp_eq_restrictTorusChernNumber`: along a map
  whose differential identifies the distribution with a tangent bundle, carrying `σ` to a two-form
  there, it is the torus clutching number of every tame complex structure on that tangent bundle.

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

/-! ### The complex-linear part of a tame linear map -/

section Fibrewise

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {β : LinearMap.BilinForm ℝ W} {J : V →ₗ[ℝ] V} {K : W →ₗ[ℝ] W} {L : V →ₗ[ℝ] W}
  (hJ : ∀ v, v ≠ 0 → 0 < β (L v) (L (J v)))

include hJ in
/-- A linear map `L` pulling a form `β` back to a form tamed by `J` is injective. -/
private theorem injective_of_tames : Function.Injective L := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra hv₀
  have hpos := hJ v hv₀
  rw [hv, map_zero, LinearMap.zero_apply] at hpos
  exact lt_irrefl _ hpos

variable (hβ : β.IsAlt) (hK : ∀ w, w ≠ 0 → 0 < β w (K w))

include hJ hβ hK in
/-- If `L` pulls the alternating form `β` back to a form tamed by `J`, and `K` is tamed by `β`,
then the complex-linear part `v ↦ (L v - K (L (J v))) / 2` of `L` is injective: if
`L v = K (L (J v))`, then `β(L v, L (J v)) = -β(L (J v), K (L (J v))) ≤ 0`. -/
private theorem injective_complexLinearPart_of_tames :
    Function.Injective (complexLinearPart J K L) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [complexLinearPart_apply, smul_eq_zero, sub_eq_zero] at hv
  have hv' := hv.resolve_left (by norm_num)
  by_contra hv₀
  have hpos := hJ v hv₀
  rw [hv'] at hpos
  by_cases hb : L (J v) = 0
  · rw [hb, map_zero] at hpos
    exact lt_irrefl _ hpos
  · linarith [hK _ hb, LinearMap.IsAlt.neg hβ (L (J v)) (K (L (J v)))]

include hJ hβ hK in
/-- If moreover `L` is surjective between finite-dimensional spaces, the complex-linear part of
`L` is bijective, since `L` is then an isomorphism and the two spaces have the same dimension. -/
private theorem bijective_complexLinearPart_of_tames [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hL : Function.Surjective L) :
    Function.Bijective (complexLinearPart J K L) := by
  have hdim := (LinearEquiv.ofBijective L ⟨injective_of_tames hJ, hL⟩).finrank_eq
  have hinj := injective_complexLinearPart_of_tames hJ hβ hK
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

end Fibrewise

section Continuity

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {B' : Type*} [TopologicalSpace B'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [FiniteDimensional ℝ F'] {W : B' → Type*} [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)]
  [∀ b, TopologicalSpace (W b)] [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul ℝ (W b)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]

/-- The complex-linear part `v ↦ (a v - K (a (J v))) / 2` of a fibrewise linear map `a` over
`f : B → B'`, from the complex structure `J` to `K`, is continuous on total spaces when `a` is. -/
private theorem continuous_complexLinearPart_totalSpace (J : Bundle.ContinuousComplexStructure F V)
    (K : Bundle.ContinuousComplexStructure F' W) {f : B → B'} (a : ∀ b, V b →ₗ[ℝ] W (f b))
    (ha : Continuous fun q : TotalSpace F V ↦ TotalSpace.mk' F' (f q.proj) (a q.proj q.snd)) :
    Continuous fun q : TotalSpace F V ↦ TotalSpace.mk' F' (f q.proj)
      (complexLinearPart (J q.proj : V q.proj →ₗ[ℝ] V q.proj)
        (K (f q.proj) : W (f q.proj) →ₗ[ℝ] W (f q.proj)) (a q.proj) q.snd) := by
  have hJc := (continuous_hom_bundle_iff fun b ↦ J b).1 J.continuous
  have hKc := (continuous_hom_bundle_iff fun b ↦ K b).1 K.continuous
  have hA : Continuous fun q : TotalSpace F V ↦
      TotalSpace.mk' F' (f q.proj) ((2⁻¹ : ℝ) • a q.proj q.snd) :=
    continuous_const.smul_totalSpace ha
  have hB : Continuous fun q : TotalSpace F V ↦
      TotalSpace.mk' F' (f q.proj) ((-2⁻¹ : ℝ) • K (f q.proj) (a q.proj (J q.proj q.snd))) :=
    continuous_const.smul_totalSpace (hKc.comp (ha.comp hJc))
  refine (hA.add_totalSpace ℝ hB).congr fun q ↦ ?_
  rw [complexLinearPart_apply, smul_sub, sub_eq_add_neg, ← neg_smul]
  rfl

end Continuity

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

/-- The complex-linear part of the differential intertwines `K` and `J`. -/
private theorem complexDiff_apply_apply (y : N) (v : TangentSpace I' y) :
    complexDiff hrange J K y (K y v) = J (f y) (complexDiff hrange J K y v) :=
  (isComplexLinear_complexLinearPart (LinearMap.ext fun w ↦ by simp)
    (LinearMap.ext fun w ↦ by simp) _).apply v

variable {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' N}
  (hσf : ∀ y v w, σ.eval₂ (f y) (mfderiv I' I f y v) (mfderiv I' I f y w) = σ'.eval₂ y v w)
  (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))
  (hJ : ∀ x (v : D x), v ≠ 0 → 0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

include hσf hK hJ in
/-- The complex-linear part of the differential is bijective: `df` pulls `σ` on `D` back to `σ'`,
tamed by `K`, while `J` is tamed by `σ`, and `df` maps `T_y N` onto `D (f y)`. -/
private theorem bijective_complexDiff (y : N) : Function.Bijective (complexDiff hrange J K y) := by
  have : FiniteDimensional ℝ (TangentSpace I' y) := inferInstanceAs (FiniteDimensional ℝ E')
  have : FiniteDimensional ℝ (TangentSpace I (f y)) := inferInstanceAs (FiniteDimensional ℝ E)
  refine bijective_complexLinearPart_of_tames (β := (σ.bilinFormAt (f y)).restrict (D (f y)))
    (fun v hv ↦ ?_) (fun v ↦ SmoothForm.isAlt_bilinFormAt σ (f y) (v : TangentSpace I (f y)))
    (fun w hw ↦ ?_) fun w ↦ ?_
  · change 0 < σ.bilinFormAt (f y) (mfderiv I' I f y v) (mfderiv I' I f y (K y v))
    rw [SmoothForm.bilinFormAt_apply, hσf]
    exact hK y v hv
  · simpa using hJ (f y) w hw
  · obtain ⟨v, hv⟩ : (w : TangentSpace I (f y)) ∈ (mfderiv I' I f y).range := by
      rw [hrange y]
      exact w.property
    exact ⟨v, Subtype.ext hv⟩

/-- The complex-linear part of the differential, as a real linear isomorphism. -/
private def complexDiffEquiv (y : N) : TangentSpace I' y ≃L[ℝ] D (f y) :=
  haveI : FiniteDimensional ℝ (TangentSpace I' y) := inferInstanceAs (FiniteDimensional ℝ E')
  (LinearEquiv.ofBijective _ (bijective_complexDiff hrange J K hσf hK hJ y)).toContinuousLinearEquiv

private theorem complexDiffEquiv_apply (y : N) (v : TangentSpace I' y) :
    complexDiffEquiv hrange J K hσf hK hJ y v = complexDiff hrange J K y v :=
  (rfl)

/-- The complex-linear part of the differential, as a real linear isomorphism, intertwines `K`
and `J`. -/
private theorem complexDiffEquiv_apply_apply (y : N) (v : TangentSpace I' y) :
    complexDiffEquiv hrange J K hσf hK hJ y (K y v) =
      J (f y) (complexDiffEquiv hrange J K hσf hK hJ y v) := by
  rw [complexDiffEquiv_apply, complexDiffEquiv_apply, complexDiff_apply_apply]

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
  exact continuous_complexLinearPart_totalSpace K J (diffInto hrange) h₁

end Comparison

/-! ### The complex-linear part of a symplectic identification of the distribution -/

section DistributionComparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {g : M → N}

variable (I') in
/-- The differential of `g` at `x`, restricted to the fibre `D x`. -/
private def diffFrom (x : M) : D x →ₗ[ℝ] TangentSpace I' (g x) :=
  (mfderiv I I' g x : TangentSpace I x →ₗ[ℝ] TangentSpace I' (g x)).comp (D x).subtype

private theorem diffFrom_apply (x : M) (v : D x) :
    diffFrom I' (g := g) x v = mfderiv I I' g x v :=
  (rfl)

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] [FiberBundle (Fin k → ℝ) (fun x ↦ D x)]
  [VectorBundle ℝ (Fin k → ℝ) (fun x ↦ D x)]
  (J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x))
  (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))

/-- The complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential of `g` on `D`, from
the complex structure `J` on `D` to the complex structure `K` on `TN`. -/
private def complexDiffFrom (x : M) : D x →ₗ[ℝ] TangentSpace I' (g x) :=
  complexLinearPart (J x : D x →ₗ[ℝ] D x)
    (K (g x) : TangentSpace I' (g x) →ₗ[ℝ] TangentSpace I' (g x)) (diffFrom I' x)

/-- The complex-linear part of the differential intertwines `J` and `K`. -/
private theorem complexDiffFrom_apply_apply (x : M) (v : D x) :
    complexDiffFrom J K x (J x v) = K (g x) (complexDiffFrom J K x v) :=
  (isComplexLinear_complexLinearPart (LinearMap.ext fun w ↦ by simp)
    (LinearMap.ext fun w ↦ by simp) _).apply v

variable {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' N}
  (hσg : ∀ x, ∀ v ∈ D x, ∀ w ∈ D x,
    σ'.eval₂ (g x) (mfderiv I I' g x v) (mfderiv I I' g x w) = σ.eval₂ x v w)
  (hJ : ∀ x (v : D x), v ≠ 0 → 0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x))
  (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hsurj : ∀ x (w : TangentSpace I' (g x)), ∃ v ∈ D x, mfderiv I I' g x v = w)

include hσg hJ hK hsurj in
/-- The complex-linear part of the differential is bijective: `dg` pulls `σ'` back to `σ` on `D`,
tamed by `J`, while `K` is tamed by `σ'`, and `dg` maps `D x` onto `T_(g x) N`. -/
private theorem bijective_complexDiffFrom (x : M) :
    Function.Bijective (complexDiffFrom (g := g) J K x) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I' (g x)) := inferInstanceAs (FiniteDimensional ℝ E')
  refine bijective_complexLinearPart_of_tames (β := σ'.bilinFormAt (g x)) (fun v hv ↦ ?_)
    (SmoothForm.isAlt_bilinFormAt σ' (g x)) (fun w hw ↦ ?_) fun w ↦ ?_
  · change 0 < σ'.bilinFormAt (g x) (mfderiv I I' g x v)
      (mfderiv I I' g x (J x v : TangentSpace I x))
    rw [SmoothForm.bilinFormAt_apply, hσg x _ v.property _ (J x v).property]
    exact hJ x v hv
  · simpa using hK (g x) w hw
  · obtain ⟨v, hv, hvw⟩ := hsurj x w
    exact ⟨⟨v, hv⟩, hvw⟩

/-- The complex-linear part of the differential on `D`, as a real linear isomorphism. -/
private def complexDiffFromEquiv (x : M) : D x ≃L[ℝ] TangentSpace I' (g x) :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  (LinearEquiv.ofBijective _
    (bijective_complexDiffFrom J K hσg hJ hK hsurj x)).toContinuousLinearEquiv

private theorem complexDiffFromEquiv_apply (x : M) (v : D x) :
    complexDiffFromEquiv J K hσg hJ hK hsurj x v = complexDiffFrom J K x v :=
  (rfl)

/-- The complex-linear part of the differential on `D`, as a real linear isomorphism, intertwines
`J` and `K`. -/
private theorem complexDiffFromEquiv_apply_apply (x : M) (v : D x) :
    complexDiffFromEquiv J K hσg hJ hK hsurj x (J x v) =
      K (g x) (complexDiffFromEquiv J K hσg hJ hK hsurj x v) := by
  rw [complexDiffFromEquiv_apply, complexDiffFromEquiv_apply, complexDiffFrom_apply_apply]

omit [FiniteDimensional ℝ E] in
/-- The complex-linear part of the differential on `D` is continuous on total spaces. -/
private theorem continuous_complexDiffFrom (hg : ContMDiff I I' 1 g) :
    Continuous fun q : TotalSpace (Fin k → ℝ) (fun x ↦ D x) ↦
      (TotalSpace.mk' E' (g q.proj) (complexDiffFrom J K q.proj q.snd) : TangentBundle I' N) :=
  -- The differential of `g`, on the subspace topology of the total space of `D`.
  continuous_complexLinearPart_totalSpace J K (diffFrom I')
    ((hg.continuous_tangentMap le_rfl).comp
      (isEmbedding_totalSpace_subbundle E (Fin k → ℝ) D).continuous)

end DistributionComparison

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
    (K.fiberEquivOfIntertwines J (complexDiffEquiv hrange J K hσf hK hJ)
      (complexDiffEquiv_apply_apply hrange J K hσf hK hJ))
    (K.continuous_fiberEquivOfIntertwines G' J (f := f) _ _ G <|
      (continuous_complexDiff hrange J K hf).congr fun q ↦ by rw [complexDiffEquiv_apply])
    u hR hT).symm

/-- **The first Chern number of a symplectic distribution along a symplectic projection.** Let
`g : M → N` be a `C¹` map whose differential maps every fibre `D x` onto the tangent space
`T_(g x) N` and carries a two-form `σ'` on `N` to `σ` on `D`, and let `K` be a continuous complex
structure on `TN` tamed by `σ'`. Then on every map `u` of the torus into `M`, the first Chern
number of `(D, σ|D)` is the torus clutching number of `(TN, K)` on `g ∘ u`. -/
theorem torusClutchingNumber_comp_eq_restrictTorusChernNumber {g : M → N}
    (hg : ContMDiff I I' 1 g)
    (hsurj : ∀ x (w : TangentSpace I' (g x)), ∃ v ∈ D x, mfderiv I I' g x v = w)
    {σ' : SmoothTwoForm I' N}
    (hσg : ∀ x, ∀ v ∈ D x, ∀ w ∈ D x,
      σ'.eval₂ (g x) (mfderiv I I' g x v) (mfderiv I I' g x w) = σ.eval₂ x v w)
    (K : Bundle.ContinuousComplexStructure E' (TangentSpace I' : N → Type _))
    (hK : ∀ y (v : TangentSpace I' y), v ≠ 0 → 0 < σ'.eval₂ y v (K y v))
    (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin k → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, M)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G' K.Fiber ((⟨g, hg.continuous⟩ : C(M, N)).comp u) =
      σ.restrictTorusChernNumber hD h G u := by
  let := hD.fiberBundle
  have := hD.vectorBundle
  obtain ⟨hJ₀, -⟩ := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose_spec
  set J := (σ.exists_compatible_restrictSymplecticForm_contMDiff hD h).choose
  have hJ : ∀ x (v : D x), v ≠ 0 →
      0 < σ.eval₂ x (v : TangentSpace I x) (J x v : TangentSpace I x) := fun x v hv ↦ by
    simpa using (hJ₀ x).tames v hv
  -- The complex-linear part `v ↦ (dg v - K (dg (J v))) / 2` of the differential on `D` is an
  -- isomorphism of complex vector bundles from `(D, J)` to the pullback of `(TN, K)`.
  exact torusClutchingNumber_map_of_continuousLinearEquiv ⟨g, hg.continuous⟩
    (J.fiberEquivOfIntertwines K (complexDiffFromEquiv J K hσg hJ hK hsurj)
      (complexDiffFromEquiv_apply_apply J K hσg hJ hK hsurj))
    (J.continuous_fiberEquivOfIntertwines G K (f := g) _ _ G' <|
      (continuous_complexDiffFrom J K hg).congr fun q ↦ by rw [complexDiffFromEquiv_apply])
    u hR hT

end TauCeti.SmoothTwoForm
