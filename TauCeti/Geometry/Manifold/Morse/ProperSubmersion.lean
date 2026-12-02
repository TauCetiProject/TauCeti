/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.VectorField.ModelChart
public import TauCeti.Topology.Maps.Proper.Basic

/-!
# A proper real function without critical points is a product projection

Let `h` be a smooth proper function `M → ℝ` without critical points on a boundaryless
finite-dimensional manifold `M`. Then `M` is homeomorphic to `h⁻¹(c) × ℝ` for every `c`, by a
homeomorphism whose second component is `h`
(`TauCeti.exists_homeomorph_prod_of_isProperMap`). This is the one-dimensional case of
Ehresmann's fibration theorem.

The proof follows the lines of a vector field `X` with `dh(X) = -1`. Such fields exist near every
point, by a chart, and the condition `dh(X) = -1` is convex, so a smooth partition of unity glues
them into a global one (`exists_contMDiffSection_forall_mem_convex_of_local`); `M` is σ-compact
since `h` is proper. Along `X` the function `h` changes at unit rate, so `X` is complete because
`h` is proper (`TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le`), and its flow
`φ` satisfies `h (φ t x) = h x - t`. The homeomorphism is `x ↦ (φ (h x - c) x, h x)`, with inverse
`(y, t) ↦ φ (c - t) y`.

## Main results

* `TauCeti.exists_homeomorph_prod_of_isProperMap`: `M ≃ₜ h⁻¹(c) × ℝ`, with second component `h`
  and the identity on `h⁻¹(c)`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
* C. Ehresmann, *Les connexions infinitésimales dans un espace fibré différentiable*, Colloque de
  topologie (espaces fibrés), Bruxelles, 1950, 29–55.
-/

public section

open Bundle Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The product structure for a manifold modelled on its model space. -/
private theorem exists_homeomorph_prod_of_isProperMap_model {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) (hp : IsProperMap h)
    (hreg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) h x ≠ 0) (c : ℝ) :
    ∃ e : M ≃ₜ h ⁻¹' {c} × ℝ, (∀ x, (e x).2 = h x) ∧ ∀ x, h x = c → ((e x).1 : M) = x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : SigmaCompactSpace M := hp.sigmaCompactSpace
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (fun x ↦ {v | mvfderiv 𝓘(ℝ, E) h x v = -1})
    (fun x ↦ (convex_singleton (-1 : ℝ)).linear_preimage (mvfderiv 𝓘(ℝ, E) h x).toLinearMap)
    fun x₀ ↦ exists_mem_nhds_contMDiffOn_mvfderiv_eq_neg_one hh (hreg x₀)
  simp only [mem_ofPred_eq] at hX
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) := X.contMDiff
  have hX1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) := hXs.of_le (by simp)
  have hhd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) h := hh.mdifferentiable (by simp)
  have hcomplete : IsCompleteVectorField X :=
    isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le hX1 hp hhd (C := 1)
      fun x ↦ by rw [hX x]; simp
  set φ := globalFlow X hX1 hcomplete
  have hφ : ∀ t x, h (φ t x) = h x - t := fun t x ↦
    apply_globalFlow_eq_sub_of_forall_mem hX1 hcomplete (U := univ)
      (fun y _ ↦ hX y) (fun _ _ ↦ mem_univ _)
  have hcancel (a b : ℝ) (x : M) : φ (a - b) (φ (b - a) x) = x := by
    rw [← Flow.map_add, sub_add_sub_cancel, sub_self, Flow.map_zero_apply]
  have hφc : ∀ x, h (φ (h x - c) x) = c := fun x ↦ by rw [hφ]; ring
  refine ⟨{ toFun x := (⟨φ (h x - c) x, hφc x⟩, h x)
            invFun p := φ (c - p.2) p.1
            left_inv x := hcancel c (h x) x
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x ↦ rfl, fun x hx ↦ ?_⟩
  · rintro ⟨⟨y, hy⟩, t⟩
    have hyc : h y = c := mem_singleton_iff.mp (mem_preimage.mp hy)
    have hty : h (φ (c - t) y) = t := by rw [hφ, hyc]; ring
    simp only [hty]
    refine Prod.ext (Subtype.ext ?_) rfl
    exact hcancel t c y
  · exact ((φ.continuous (hh.continuous.sub continuous_const) continuous_id).subtype_mk _).prodMk
      hh.continuous
  · exact φ.continuous (continuous_const.sub continuous_snd)
      (continuous_subtypeVal.comp continuous_fst)
  · -- The anonymous homeomorphism has no named application lemma; reduce its first coordinate.
    change φ (h x - c) x = x
    rw [hx, sub_self, Flow.map_zero_apply]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **A proper real function without critical points is a product projection.** If `h` is a
smooth proper function without critical points on a boundaryless finite-dimensional manifold `M`,
then for every `c`, `M` is homeomorphic to `h⁻¹(c) × ℝ` by a homeomorphism whose second component
is `h` and which is the identity on `h⁻¹(c)`. -/
theorem exists_homeomorph_prod_of_isProperMap {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hp : IsProperMap h) (hreg : ∀ x, mfderiv I 𝓘(ℝ) h x ≠ 0) (c : ℝ) :
    ∃ e : M ≃ₜ h ⁻¹' {c} × ℝ, (∀ x, (e x).2 = h x) ∧ ∀ x, h x = c → ((e x).1 : M) = x := by
  set e₀ := BoundarylessModel.homeomorph I M with he₀
  let M' := BoundarylessModel I M
  set h' : M' → ℝ := h ∘ e₀.symm with hh'_def
  have : T2Space M' := e₀.symm.isEmbedding.t2Space
  have hh' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h' := by
    have hd := (BoundarylessModel.diffeomorph I (M := M) ∞).symm.contMDiff
    rw [BoundarylessModel.coe_diffeomorph_symm, ← he₀] at hd
    exact hh.comp hd
  have hp' : IsProperMap h' := hp.comp e₀.symm.isProperMap
  have hreg' : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) h' y ≠ 0 := by
    intro y h0
    rw [hh'_def, he₀, BoundarylessModel.mfderiv_source_eq_zero_iff] at h0
    exact hreg _ h0
  obtain ⟨e', he', he'c⟩ := exists_homeomorph_prod_of_isProperMap_model hh' hp' hreg' c
  refine ⟨e₀.trans (e'.trans ((e₀.symm.subtype (p := (· ∈ h' ⁻¹' {c})) (q := (· ∈ h ⁻¹' {c}))
    (fun _ ↦ Iff.rfl)).prodCongr (Homeomorph.refl ℝ))), fun x ↦ ?_, fun x hx ↦ ?_⟩
  · -- Reduce the product transport to its real coordinate; there is no projection lemma for it.
    change (e' (e₀ x)).2 = h x
    rw [he', hh'_def, comp_apply, Homeomorph.symm_apply_apply]
  · -- Reduce the subtype transport to its underlying map; it has no application-coercion lemma.
    change e₀.symm ((e' (e₀ x)).1 : M') = x
    rw [he'c _ (by rw [hh'_def, comp_apply, Homeomorph.symm_apply_apply, hx]),
      Homeomorph.symm_apply_apply]

end TauCeti
