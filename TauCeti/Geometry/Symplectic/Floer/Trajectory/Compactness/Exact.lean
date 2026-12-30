/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Exact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation

/-!
# Floer cylinders in a compact subset of an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, and let
`Q ⊆ M` be compact, such as a sublevel set of the radial coordinate on the completion of a Liouville
domain. A Floer cylinder is a map `u : ℝ × ℝ → M` of period one in `t` solving the Floer equation
`(du - X_K)^{0,1} = 0` for a perturbation `K = K_s ds + K_t dt` and almost complex structures
`J(s, t)` tamed by `ω`. No bubbles form along Floer cylinders with values in `Q`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Exact`). This file states the consequences on the
whole cylinder, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **A uniform bound on the energy density**
  (`exists_forall_floerEnergyDensity_le_of_ends_of_mextDeriv_eq`). Let `K` be of period one in
  `t`, and let `K` and `J` be independent of `s` for `s ≤ a` and for `s ≥ b`, as for a continuation
  homotopy. Then one constant bounds the Floer energy density, at every point of the cylinder, of
  every Floer cylinder with values in `Q`. On the window `a - 1 ≤ s ≤ b + 1` this is the bound on a
  compact subset of the domain. A point with `s < a - 1` is translated to `s = a - 1`: the
  translated cylinder solves the same equation on the half-plane `s < a`; and similarly for
  `s > b + 1`.
* **Compactness without bubbling** (`exists_tendstoLocallyUniformly_comp_subseq_of_mextDeriv_eq`).
  Every sequence of Floer cylinders with values in `Q` has a subsequence converging in `C¹` on
  compact subsets of the whole cylinder to a Floer cylinder with values in `Q`, whose energy is at
  most any common bound on their energies.

For closed weakly exact manifolds the corresponding compactness theorem, for cylinders of bounded
energy, is in `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.WeaklyExact`. As there,
energy may still escape along the ends `s → ±∞`, where the sequence breaks at periodic orbits.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer cylinders in the completion of a Liouville domain).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Q : Set M} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Let the data be independent of `s` for `s ∈ S`. A bound on the energy density at `(σ, t)`,
`σ ∈ S`, of the Floer solutions on `S × ℝ` bounds the energy density at `(s, t)` of a solution on
the whole plane, if the translation by `s - σ` maps `S` into itself. -/
private theorem floerEnergyDensity_le_of_translate {S : Set ℝ} {σ s t A : ℝ}
    (hKs : ∀ r ∈ S, ∀ t, Ks (r, t) = Ks (σ, t)) (hKt : ∀ r ∈ S, ∀ t, Kt (r, t) = Kt (σ, t))
    (hJ : ∀ r ∈ S, ∀ t, J (r, t) = J (σ, t)) (hσ : σ ∈ S) (hS : ∀ r ∈ S, r + (s - σ) ∈ S)
    (hA : ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (S ×ˢ univ) →
      MapsTo u (S ×ˢ univ) Q →
      (∀ w ∈ S ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J w (u w))
        (ω.perturbedMFDeriv Ks Kt u w).toLinearMap) → ω.floerEnergyDensity Ks Kt u (σ, t) ≤ A)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (huQ : ∀ z, u z ∈ Q)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    ω.floerEnergyDensity Ks Kt u (s, t) ≤ A := by
  -- On `S × ℝ` the data are invariant under the translation by `(s - σ, 0)`.
  have hdat : ∀ w ∈ S ×ˢ (univ : Set ℝ), Ks (w + (s - σ, 0)) = Ks w ∧
      Kt (w + (s - σ, 0)) = Kt w ∧ J (w + (s - σ, 0)) = J w := fun ⟨r, t⟩ ⟨hr, _⟩ ↦ by
    simp only [Prod.mk_add_mk, add_zero]
    exact ⟨(hKs _ (hS r hr) t).trans (hKs r hr t).symm,
      (hKt _ (hS r hr) t).trans (hKt r hr t).symm, (hJ _ (hS r hr) t).trans (hJ r hr t).symm⟩
  have hst : (s, t) = (σ, t) + (s - σ, 0) := by simp
  obtain ⟨hs, ht, -⟩ := hdat (σ, t) ⟨hσ, mem_univ t⟩
  rw [hst, ← floerEnergyDensity_comp_add_right, ω.floerEnergyDensity_congr_perturbation _ hs ht]
  refine hA (hu.comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn (fun _ _ ↦ huQ _)
    fun w hw ↦ ?_
  obtain ⟨hs, ht, hJw⟩ := hdat w hw
  rw [← hJw]
  exact isComplexLinearMap_perturbedMFDeriv_comp_add_right ω hs ht (hfl (w + (s - σ, 0)))

namespace IsNondegenerate

/-- **A uniform bound for Floer cylinders in a compact subset of an exact manifold.** Let `ω = dα`
be a nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact. Let `K = K_s ds + K_t dt` have
`C²` components of period one in `t`, and let `J(z, x)` be almost complex structures tamed by `ω`
and `C¹` in the charts of `M`, with every frozen structure `J(z, ·)` a smooth almost complex
structure. Let `K` and `J` be independent of `s` for `s ≤ a` and for `s ≥ b`. Let `e : M → F` be a
`C¹` map into a normed space, injective on `Q`. Then there is a constant `A` bounding, on the whole
plane, the Floer energy density of every smooth solution `u : ℝ × ℝ → M` of the Floer equation
`(du - X_K)^{0,1} = 0` of period one in `t` with values in `Q`. No bound on the energy of `u` is
needed. -/
theorem exists_forall_floerEnergyDensity_le_of_ends_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry Kt))
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J)
      (univ ×ˢ (extChartAt I x).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJs : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) :
    ∃ A, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u →
      (∀ s t, u (s, t + 1) = u (s, t)) → (∀ z, u z ∈ Q) →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      ∀ z, ω.floerEnergyDensity Ks Kt u z ≤ A := by
  -- The bound on compact subsets of an open set, for each of three regions of the cylinder.
  have hbd {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V) :=
    have hmono (x : M) : V ×ˢ (extChartAt I x).target ⊆ univ ×ˢ (extChartAt I x).target :=
      prod_mono (subset_univ V) subset_rfl
    hω.exists_forall_floerEnergyDensity_le_of_mextDeriv_eq hα hQ hV
      (fun x ↦ (hJ x).mono (hmono x))
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1) fun z _ x ↦ hKs (z, x))
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1) fun z _ x ↦ hKt (z, x))
      (fun z _ ↦ hJt z) (fun z _ ↦ hJs z) he he_inj hD hDV
  obtain ⟨A₁, hA₁⟩ := hbd (isOpen_Iio.prod isOpen_univ)
    (isCompact_singleton.prod isCompact_Icc : IsCompact ({a - 1} ×ˢ Icc (0 : ℝ) 1))
    (prod_mono (singleton_subset_iff.2 (sub_one_lt a)) (subset_univ _))
  obtain ⟨A₂, hA₂⟩ := hbd isOpen_univ
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (a - 1) (b + 1) ×ˢ Icc (0 : ℝ) 1))
    (subset_univ _)
  obtain ⟨A₃, hA₃⟩ := hbd (isOpen_Ioi.prod isOpen_univ)
    (isCompact_singleton.prod isCompact_Icc : IsCompact ({b + 1} ×ˢ Icc (0 : ℝ) 1))
    (prod_mono (singleton_subset_iff.2 (lt_add_one b)) (subset_univ _))
  refine ⟨max A₁ (max A₂ A₃), fun u hu hper huQ hfl ⟨s, t⟩ ↦ ?_⟩
  -- By periodicity `t` may be taken in `[0, 1)`.
  obtain ⟨t', ht', htt'⟩ := (show Periodic (fun t ↦ ω.floerEnergyDensity Ks Kt u (s, t)) 1 from
    ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper hper s).exists_mem_Ico₀ one_pos t
  have ht := Ico_subset_Icc_self ht'
  refine htt'.trans_le ?_
  rcases lt_or_ge s (a - 1) with hs | hs
  · have ha : a - 1 ≤ a := (sub_one_lt a).le
    exact le_max_of_le_left <| floerEnergyDensity_le_of_translate (S := Iio a) (σ := a - 1)
      (fun r hr t ↦ (hKsa r t (le_of_lt hr)).trans (hKsa _ t ha).symm)
      (fun r hr t ↦ (hKta r t (le_of_lt hr)).trans (hKta _ t ha).symm)
      (fun r hr t ↦ (hJa r t (le_of_lt hr)).trans (hJa _ t ha).symm) (sub_one_lt a)
      (fun r hr ↦ by rw [mem_Iio] at hr ⊢; linarith)
      (fun u hu huQ hfl ↦ hA₁ hu huQ hfl _ ⟨rfl, ht⟩) hu huQ hfl
  rcases le_or_gt s (b + 1) with hs' | hs'
  · exact le_max_of_le_right (le_max_of_le_left
      (hA₂ hu.contMDiffOn (fun z _ ↦ huQ z) (fun z _ ↦ hfl z) _ ⟨⟨hs, hs'⟩, ht⟩))
  · have hb : b ≤ b + 1 := (lt_add_one b).le
    exact le_max_of_le_right <| le_max_of_le_right <|
      floerEnergyDensity_le_of_translate (S := Ioi b) (σ := b + 1)
        (fun r hr t ↦ (hKsb r t (le_of_lt hr)).trans (hKsb _ t hb).symm)
        (fun r hr t ↦ (hKtb r t (le_of_lt hr)).trans (hKtb _ t hb).symm)
        (fun r hr t ↦ (hJb r t (le_of_lt hr)).trans (hJb _ t hb).symm) (lt_add_one b)
        (fun r hr ↦ by rw [mem_Ioi] at hr ⊢; linarith)
        (fun u hu huQ hfl ↦ hA₃ hu huQ hfl _ ⟨rfl, ht⟩) hu huQ hfl

/-- **Compactness of Floer cylinders in a compact subset of an exact manifold.** Let `ω = dα` be a
nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact. Let `K = K_s ds + K_t dt` have `C²`
components and let `J(z, x)` be almost complex structures tamed by `ω` and `C¹` in the charts of
`M`, with every frozen structure `J(z, ·)` a smooth almost complex structure. Let `e : M → F` be a
`C¹` map into a normed space, injective on `Q`. Let `uₙ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `(du - X_K)^{0,1} = 0`, of period one in `t`, with values in `Q`. Then no bubbling
occurs: there are a subsequence `φ` and a map `v` of period one in `t` such that, along `φ`,

* `v` is `C¹` with values in `Q`, and the solutions converge to `v` locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `x ∈ Q`, the derivatives of the coordinate expressions
  `extChartAt I x ∘ u_{φ n}` converge to the derivative of `extChartAt I x ∘ v` locally uniformly
  on the open set of points at which `v` lies in the source of the chart at `x`;
* `v` solves the Floer equation, and if the `uₙ` have integrable energy density over the strip
  `ℝ × [0, 1)` and energy over it at most `E₀`, so does `v`.

The convergence needs no bound on the energies, and the data need not be independent of `s` near the
ends. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry Kt))
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J)
      (univ ×ˢ (extChartAt I x).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJs : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n))
    (hper : ∀ n s t, u n (s, t + 1) = u n (s, t)) (huQ : ∀ n z, u n z ∈ Q)
    (hfl : ∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedMFDeriv Ks Kt (u n) z).toLinearMap) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧
      (∀ z, v z ∈ Q) ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ x ∈ Q, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ u (φ n)))
        (fderiv ℝ (extChartAt I x ∘ v)) atTop (v ⁻¹' (extChartAt I x).source)) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv Ks Kt v z).toLinearMap) ∧
      ∀ ⦃E₀ : ℝ⦄, (∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) (univ ×ˢ Ico 0 1)) →
        (∀ n, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u n) z ≤ E₀) →
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
          ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v z ≤ E₀ := by
  obtain ⟨φ, v, hφ, hv, hvQ, hconv, hpt, hdconv, hvfl, hE⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_of_mextDeriv_eq hα hQ isOpen_univ hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1) fun z _ x ↦ hKs (z, x))
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1) fun z _ x ↦ hKt (z, x))
      (fun z _ ↦ hJt z) (fun z _ ↦ hJs z) he he_inj (fun n ↦ (hu n).contMDiffOn)
      (fun n z _ ↦ huQ n z) fun n z _ ↦ hfl n z
  simp only [mem_univ, true_implies, univ_inter] at hpt hdconv hvfl
  refine ⟨φ, v, hφ, contMDiffOn_univ.1 hv, fun z ↦ hvQ (mem_univ z), fun s t ↦ ?_,
    tendstoLocallyUniformlyOn_univ.1 hconv, hpt, hdconv, hvfl,
    fun _ ↦ hE (MeasurableSet.univ.prod measurableSet_Ico) (subset_univ _)⟩
  exact tendsto_nhds_unique (hpt (s, t + 1)) ((hpt (s, t)).congr fun n ↦ (hper (φ n) s t).symm)

end IsNondegenerate

end TauCeti.SmoothTwoForm
