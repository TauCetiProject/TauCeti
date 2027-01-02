/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Truncation

/-!
# Generic regularity of families of Floer data on a domain with ends

Let `(V, ω)` be a symplectic vector space and `U ⊆ ℝ × ℝ` a connected open set with finite
complement and a conformal weight `ρ` of bounded geometry, such as the plane or the pair of pants
with its cylindrical weight. Let `(J_q, K_{s,q}, K_{t,q})` be a smooth family of Floer data on `U`,
with parameter `q` in an open subset `O` of a finite-dimensional space `P`. Suppose that off a
compact subset of `U` the data do not depend on `q` and belong to finitely many compact families, as
they do on cylindrical ends.

The generic regularity theorem for conformal Floer solutions
(`frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_ne_zero`, in the
namespace `TauCeti.SymplecticForm`) asks for bounds on the data that are uniform in the target `V`,
and treats the solutions at finite `W^{1,p}` distance from countably many reference maps. This file
removes both conditions for solutions with values in a compact set `B` that are sorted into
countably many classes, two solutions in the same class being at finite `W^{1,p}` distance from each
other. In the applications the classes are given by the asymptotic orbits.

* The bounds are obtained by truncating the data away from `B`
  (`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Truncation`), which changes neither the
  solutions in `B` nor the linearized operators along them.
* One solution from each class that occurs for some perturbation and some parameter serves as the
  reference map. The Floer operator of the unperturbed data vanishes along it off a compact set, so
  it lies in `Lᵖ`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_classes`: arbitrarily
  small perturbations `χ(q) h ds`, with `h` supported in a given compact set, make the
  extended operator onto at all the solutions in the classes at the parameters with `χ(q) ≠ 0`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on generic regularity by Hamiltonian perturbations.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Section 8.3.
-/

public section

noncomputable section

open Filter Set Function Topology MeasureTheory TopologicalSpace
open TauCeti.ConformalSobolev
open scoped ENNReal NNReal Distributions

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U Z : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {O : Set P} {χ : P → ℝ}
  {C : Compacts ((ℝ × ℝ) × V)} {J J' : P → ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt Ks' Kt' : P → ℝ × ℝ → V → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- Let `w` solve the Floer equation of the perturbed data at some parameter `q`. If the data vary
over a compact set only, then the Floer operator of the unperturbed data at another parameter `a`
vanishes along `w` off a compact set, so it lies in every `Lᵖ` in the orthonormal frame. -/
private theorem memLp_inv_sqrt_smul_floerOperator_of_forall_floerOperator_eq_zero
    (hρ : IsWeight U ρ) {a q : P} (ha : a ∈ O) (hq : q ∈ O)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J)) ((O ×ˢ U) ×ˢ univ))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ U) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ U) ×ˢ univ))
    (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (heq : ∀ q ∈ O, ∀ z ∈ U, z ∉ Z → J q z = J a z ∧ Ks q z = Ks a z ∧ Kt q z = Kt a z)
    {c : ℝ} {h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)} {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w U)
    (hw0 : ∀ z ∈ U, ω.floerOperator (J q) (fun z y ↦ Ks q z y + c * h (z, y)) (Kt q) w z = 0) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p (areaMeasure U ρ) := by
  have hs : MapsTo (Prod.mk a) U (O ×ˢ U) := fun _ ↦ mk_mem_prod ha
  refine ω.memLp_inv_sqrt_smul_floerOperator_of_eq_zero_of_notMem hρ
    (hZ.union (C.isCompact.image continuous_fst))
    (union_subset hZU (image_subset_iff.2 fun _ hz ↦ (hCU hz).1))
    (hJ.comp_prodMap_prodMk_right hs).continuousOn
    ((hKs.comp_prodMap_prodMk_right hs).of_le (mod_cast le_top))
    ((hKt.comp_prodMap_prodMk_right hs).of_le (mod_cast le_top)) hw (fun z hz hzZ ↦ ?_) p
  obtain ⟨h₁, h₂, h₃⟩ := heq q hq z hz fun h ↦ hzZ (.inl h)
  rw [← hw0 z hz]
  refine ω.floerOperator_congr_data w h₁.symm (funext fun y ↦ ?_) h₃.symm
  rw [h.zero_on_compl fun hy ↦ hzZ (.inr ⟨_, hy, rfl⟩), ← h₂]
  simp

/-- A family of data that varies over a compact set only, is bounded in `J` at the base parameter
and is uniformly `C¹` in the target there, is a compactly varying family of every order. -/
private theorem isCompactlyVaryingFloerFamily_of_isUniformlyContDiffOn (hO : IsOpen O) {a : P}
    (ha : a ∈ O) (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J)) ((O ×ˢ U) ×ˢ univ))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ U) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ U) ×ˢ univ))
    (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (heq : ∀ q ∈ O, ∀ z ∈ U, z ∉ Z → J q z = J a z ∧ Ks q z = Ks a z ∧ Kt q z = Kt a z)
    (h0 : ∀ z ∉ U, J a z = 0 ∧ Ks a z = 0 ∧ Kt a z = 0) (hM : ∃ M, ∀ z y, ‖J a z y‖ ≤ M)
    (hJu : IsUniformlyContDiffOn 1 U univ (J a))
    (hGu : IsUniformlyContDiffOn 1 U univ (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a)))
    (m : ℕ) : IsCompactlyVaryingFloerFamily ω U ρ Z O a m J Ks Kt := by
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨hJd, ⟨K, hK⟩, -⟩ := (hJu.isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z hz ↦ (h0 z hz).1
  obtain ⟨hGd, ⟨L, hL⟩, -⟩ := (hGu.isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z hz ↦ by
      ext1 y
      simp [floerConformalZerothOrder_def, floerZerothOrder_def, h0 z hz]
  exact
    { isOpen := hO
      base_mem := ha
      isCompact := hZ
      subset := hZU
      contDiffOn_structure := hJ.of_le (mod_cast hle (m + 1))
      contDiffOn_ds := hKs.of_le (mod_cast hle (m + 2))
      contDiffOn_dt := hKt.of_le (mod_cast hle (m + 2))
      eq_base := heq
      exists_norm_le := hM
      exists_lipschitzWith_structure := ⟨K, fun z ↦
        lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hJd z y).differentiableAt) (hK z)⟩
      exists_lipschitzWith_zerothOrder := ⟨L, fun z ↦
        lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hGd z y).differentiableAt) (hL z)⟩ }

/-- A conformal Floer solution solves the Floer equation of all data that agree with the given ones
near its graph. -/
private theorem IsConformalFloerSolution.congr_data {A A' : ℝ × ℝ → V → V →L[ℝ] V}
    {k l k' l' : ℝ × ℝ → V → ℝ} {w u : ℝ × ℝ → V}
    (hu : ω.IsConformalFloerSolution U ρ p A k l w u)
    (h : ∀ z ∈ U, ∀ᶠ y in 𝓝 (u z), A' z y = A z y ∧ k' z y = k z y ∧ l' z y = l z y) :
    ω.IsConformalFloerSolution U ρ p A' k' l' w u where
  contDiffAt := hu.contDiffAt
  exists_ae_eq_orthonormalJet := hu.exists_ae_eq_orthonormalJet
  exists_bound := hu.exists_bound
  floerOperator_eq_zero z hz := by
    rw [← hu.floerOperator_eq_zero z hz]
    exact ω.floerOperator_congr_data_of_eventuallyEq u (h z hz).self_of_nhds.1
      ((h z hz).mono fun _ hy ↦ hy.2.1) ((h z hz).mono fun _ hy ↦ hy.2.2)

variable [FiniteDimensional ℝ P] [UniformConvexSpace V] {B : Set V} {α ι : Type*} [Countable α]
  [Finite ι] {H : ι → ℝ → V → ℝ} {Je : ι → ℝ → V → V →L[ℝ] V}

/-- The density theorem for data with bounds that are uniform in the target: the generic regularity
theorem for conformal Floer solutions, with one solution from each class as reference map. -/
private theorem frequently_nhds_zero_forall_surjective_of_isUniformlyContDiffOn (hO : IsOpen O)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hUf : Uᶜ.Finite)
    (hp : 2 < p) (hpt : p ≠ ∞) {a : P} (ha : a ∈ O)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J)) ((O ×ˢ U) ×ˢ univ))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ U) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ U) ×ˢ univ))
    (hJJ : ∀ q ∈ O, ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (heq : ∀ q ∈ O, ∀ z ∈ U, z ∉ Z → J q z = J a z ∧ Ks q z = Ks a z ∧ Kt q z = Kt a z)
    (h0 : ∀ z ∉ U, J a z = 0 ∧ Ks a z = 0 ∧ Kt a z = 0) (hM : ∃ M, ∀ z y, ‖J a z y‖ ≤ M)
    (hJu : ∀ n, IsUniformlyContDiffOn n U univ (J a))
    (hGu : ∀ n, IsUniformlyContDiffOn n U univ
      (ω.floerConformalZerothOrder ρ (J a) (Ks a) (Kt a)))
    (hB : IsCompact B) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U)
    (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    {S : 𝓓_{C}((ℝ × ℝ) × V, ℝ) → P → α → Set (ℝ × ℝ → V)} {n : α → ℕ}
    (hSB : ∀ h, ∀ q ∈ O, ∀ i, ∀ u ∈ S h q i, MapsTo u U B)
    (hS : ∀ h h', ∀ q ∈ O, ∀ q' ∈ O, ∀ i, ∀ u ∈ S h q i, ∀ w ∈ S h' q' i,
      ω.IsConformalFloerSolution U ρ p (J q) (fun z y ↦ Ks q z y + χ q * h (z, y)) (Kt q) w u)
    (hSn : ∀ h, ∀ q ∈ O, ∀ i, ∀ u ∈ S h q i,
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * h (z, y))
        (Kt q) u).IsFredholm ∧
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * h (z, y))
        (Kt q) u).index + Module.finrank ℝ P ≤ n i) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × V, ℝ)), ∀ q ∈ O, χ q ≠ 0 → ∀ i, ∀ u ∈ S h q i,
      Surjective (ω.floerConformalExtendedOperator U ρ p J
        (fun q z y ↦ Ks q z y + χ q * h (z, y)) Kt u q) := by
  have hw := hρ.isWeight
  have hUo := hw.isOpen
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  -- One reference map for each class that occurs for some perturbation and some parameter.
  let I := {i : α // ∃ h, ∃ q ∈ O, (S h q i).Nonempty}
  choose g q' hq' w hwS using fun i : I ↦ i.property
  have hsol (i : I) := hS _ _ _ (hq' i) _ (hq' i) _ _ (hwS i) _ (hwS i)
  have hw₁ (i : I) : ContDiffOn ℝ 1 (w i) U := fun z hz ↦
    (((hsol i).contDiffAt z hz).of_le one_le_two).contDiffWithinAt
  -- The derivatives are bounded on `U`, and the complement of `U` is finite.
  have hwd (i : I) : ∃ b, ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ b := by
    obtain ⟨b, hb⟩ := (hsol i).exists_bound
    obtain ⟨b', hb'⟩ := (hUf.image fun z ↦ ‖(√(ρ z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖).bddAbove
    refine ⟨b ⊔ b', fun z ↦ ?_⟩
    by_cases hz : z ∈ U
    · exact (hb z hz).trans le_sup_left
    · exact (hb' (mem_image_of_mem _ hz)).trans le_sup_right
  choose b hb using hwd
  obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
  refine (frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_ne_zero (ω := ω)
    (w := w) (m := fun i ↦ n i + 1) (n := fun i : I ↦ n i)
    (fun i ↦ isCompactlyVaryingFloerFamily_of_isUniformlyContDiffOn hO ha hJ hKs hKt hZ hZU heq h0
      hM (hJu 1) (hGu 1) _) (fun i ↦ Nat.le_add_left 1 _) (fun i ↦ Nat.le_succ _) hρ hUc hp hpt hCU
    (fun i ↦ hχ.of_le (mod_cast hle (n i + 1 + 2))) hJJ
    (fun i z hz ↦ ((hw₁ i).contDiffAt (hUo.mem_nhds hz)).differentiableAt one_ne_zero) hb
    (fun i ↦ memLp_inv_sqrt_smul_floerOperator_of_forall_floerOperator_eq_zero hw ha (hq' i) hCU hJ
      hKs hKt hZ hZU heq (hw₁ i) (hsol i).floerOperator_eq_zero)
    fun i ↦ contDiff_floerConformalSection_of_isUniformlyContDiffOn
      (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hUo.measurableSet) hw.aemeasurable
      (((hw₁ i).continuousOn.aestronglyMeasurable hUo.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous) (fun z hz ↦ hR _ (hSB _ _ (hq' i) _ _ (hwS i) hz))
      (fun z _ ↦ hb i z) (fun z _ ↦ hM.choose_spec z) (hJu (n i + 1)) (hGu (n i + 1))).mono
    fun h hh q hq hχq i u hu ↦ ?_
  let i' : I := ⟨i, h, q, hq, u, hu⟩
  exact hh i' q hq hχq u (hS _ _ _ hq _ (hq' i') _ _ hu _ (hwS i'))
    ⟨z₀, hz₀, hC _ (hSB _ _ hq _ _ hu hz₀)⟩ (hSn _ _ hq _ _ hu).1 (hSn _ _ hq _ _ hu).2

/-- **One small perturbation makes the solutions in a compact set regular.** Let `U ⊆ ℝ × ℝ` be a
connected open set with finite complement and a smooth conformal weight `ρ` of bounded geometry, and
let `(J_q, K_{s,q}, K_{t,q})` be Floer data on `U`, smooth on `O × U × V` for an open subset `O` of
a finite-dimensional space, with `J_q(z, y)² = -1`. Suppose that at the points `z` of `U` off a
compact set `Z ⊆ U` the data do not depend on `q ∈ O` and are of the form `J_i(t, y)`,
`a H_i(τ, y)` and `b H_i(τ, y)`, for one of finitely many indices `i`, for `τ, t ∈ [0, 1]`, and for
numbers `a`, `b` with `|ρ(z)^(-1/2) a| ≤ 1` and `|ρ(z)^(-1/2) b| ≤ 1`, where `H_i` and `J_i` are
smooth.

Let `C ⊆ U × V` be a compact set whose interior contains `{z₀} × B` for a compact set `B ⊆ V` and a
point `z₀ ∈ U`, and let `χ` be a smooth function on `O`. For every `h` in the space of smooth
functions supported in `C` and every `q ∈ O` let `S h q i` be sets of maps from `U` to `B`, for `i`
in a countable set of classes, such that for `2 < p < ∞`

* every `u ∈ S h q i` is a conformal Floer solution of the data `(J_q, K_{s,q} + χ(q) h, K_{t,q})`
  at finite `W^{1,p}` distance from every `w ∈ S h' q' i`
  (`TauCeti.SymplecticForm.IsConformalFloerSolution`);
* its linearized operator `D_{q,u}` on `W^{1,p}` is Fredholm with `ind D_{q,u} + dim P ≤ n i`.

Then every neighbourhood of `0`, for the `C^∞` topology, contains an `h` such that for all `q ∈ O`
with `χ(q) ≠ 0` and all `u` in the sets `S h q i` the extended operator
`(η, μ) ↦ D_{q,u} η + S μ` of the family `(J_q, K_{s,q} + χ(q) h, K_{t,q})` on `W^{1,p}` is onto. No
bound on the data is assumed in the target. -/
theorem frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_classes
    (hO : IsOpen O) (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    (hρ : HasBoundedGeometry U ρ) (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hUc : IsPreconnected U)
    (hUf : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J)) ((O ×ˢ U) ×ˢ univ))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ U) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ U) ×ˢ univ))
    (hJJ : ∀ q ∈ O, ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hZ : IsCompact Z) (hZU : Z ⊆ U) (hH : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H i)))
    (hJe : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je i)))
    (hend : ∀ z ∈ U, z ∉ Z → ∃ i, ∃ τ ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ,
      |(√(ρ z))⁻¹ * a| ≤ 1 ∧ |(√(ρ z))⁻¹ * b| ≤ 1 ∧ ∀ q ∈ O,
        J q z = Je i t ∧ (∀ y, Ks q z y = a * H i τ y) ∧ ∀ y, Kt q z y = b * H i τ y)
    (hB : IsCompact B) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U)
    (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    {S : 𝓓_{C}((ℝ × ℝ) × V, ℝ) → P → α → Set (ℝ × ℝ → V)} {n : α → ℕ}
    (hSB : ∀ h, ∀ q ∈ O, ∀ i, ∀ u ∈ S h q i, MapsTo u U B)
    (hS : ∀ h h', ∀ q ∈ O, ∀ q' ∈ O, ∀ i, ∀ u ∈ S h q i, ∀ w ∈ S h' q' i,
      ω.IsConformalFloerSolution U ρ p (J q) (fun z y ↦ Ks q z y + χ q * h (z, y)) (Kt q) w u)
    (hSn : ∀ h, ∀ q ∈ O, ∀ i, ∀ u ∈ S h q i,
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * h (z, y))
        (Kt q) u).IsFredholm ∧
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * h (z, y))
        (Kt q) u).index + Module.finrank ℝ P ≤ n i) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × V, ℝ)), ∀ q ∈ O, χ q ≠ 0 → ∀ i, ∀ u ∈ S h q i,
      Surjective (ω.floerConformalExtendedOperator U ρ p J
        (fun q z y ↦ Ks q z y + χ q * h (z, y)) Kt u q) := by
  obtain rfl | ⟨a, ha⟩ := O.eq_empty_or_nonempty
  · simp
  have hUo := hρ.isWeight.isOpen
  obtain ⟨J', Ks', Kt', hJ', hKs', hKt', h0, hag, hJr, hJK, hu⟩ :=
    ω.exists_floerFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn hUo hρs hρ.isWeight.pos hZ
      hZU hH hJe (fun q hq z hz hzZ ↦ by
        obtain ⟨i, τ, hτ, t, ht, a, b, ha, hb, h⟩ := hend z hz hzZ
        exact ⟨i, τ, hτ, t, ht, a, b, ha, hb, h q hq⟩) hJ hKs hKt hB
  have heq (q) (hq : q ∈ O) (z) (hz : z ∈ U) (hzZ : z ∉ Z) :
      J' q z = J' a z ∧ Ks' q z = Ks' a z ∧ Kt' q z = Kt' a z := by
    obtain ⟨i, τ, -, t, -, c, d, -, -, h⟩ := hend z hz hzZ
    obtain ⟨⟨h₁, h₂, h₃⟩, h₁', h₂', h₃'⟩ := And.intro (h q hq) (h a ha)
    exact hJK q a z (h₁.trans h₁'.symm) (funext fun y ↦ (h₂ y).trans (h₂' y).symm)
      (funext fun y ↦ (h₃ y).trans (h₃' y).symm)
  have hJJ' (q) (hq : q ∈ O) (z) (hz : z ∈ U) (y) :
      J' q z y ∘L J' q z y = -ContinuousLinearMap.id ℝ V := by
    obtain ⟨y', hy'⟩ := hJr q z hz (mem_range_self y)
    exact hy' ▸ hJJ q hq z hz y'
  -- The perturbed truncated data agree with the perturbed data near the graphs of the solutions.
  have hagS {h q i u} (hq : q ∈ O) (hu : u ∈ S h q i) (z) (hz : z ∈ U) : ∀ᶠ y in 𝓝 (u z), ∀ q,
      J' q z y = J q z y ∧ Ks' q z y + χ q * h (z, y) = Ks q z y + χ q * h (z, y) ∧
        Kt' q z y = Kt q z y :=
    (eventually_nhdsSet_iff_forall.1 hag _ (hSB _ _ hq _ _ hu hz)).mono fun y hy q ↦ by
      simp [hy q z hz]
  refine (frequently_nhds_zero_forall_surjective_of_isUniformlyContDiffOn (S := S) (n := n) hO hχ
    hCU hρ hUc hUf hp hpt ha hJ' hKs' hKt' hJJ' hZ hZU heq (h0 a) (hu a ha).1
    (fun n ↦ ((hu a ha).2 n).1) (fun n ↦ ((hu a ha).2 n).2) hB hz₀ hC hSB
    (fun h h' q hq q' hq' i u hu w hw ↦ (hS h h' q hq q' hq' i u hu w hw).congr_data
      fun z hz ↦ (hagS hq hu z hz).mono fun y hy ↦ hy q)
    fun h q hq i u hu ↦ ?_).mono fun h hh q hq hχq i u hu ↦ ?_
  · rw [ω.floerConformalW1pOperator_congr_data_of_eventuallyEq hUo.measurableSet ρ p
      fun z hz ↦ (hagS hq hu z hz).mono fun y hy ↦ hy q]
    exact hSn h q hq i u hu
  · have h' := hh q hq hχq i u hu
    rwa [ω.floerConformalExtendedOperator_congr_data_of_eventuallyEq hUo.measurableSet
      fun z hz ↦ .of_forall fun q ↦ (hagS hq hu z hz).mono fun y hy ↦ hy q] at h'

end TauCeti.SymplecticForm
