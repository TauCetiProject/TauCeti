/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
import TauCeti.MeasureTheory.Function.Lp.Operator.Orbit
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Unitary models of strongly continuous representations of compact groups

Let `π` be a strongly continuous representation of a compact group `G` on a Hilbert space `V`, which
need not be finite-dimensional, and need not be unitary or continuous in the operator norm. Every
vector `v` has the orbit function `g ↦ π(g⁻¹) v`, which is continuous and so lies in `L²(G; V)`, for
the normalized Haar measure. The **orbit map** `J : V → L²(G; V)`, `(J v)(g) = π(g⁻¹) v`,
intertwines `π` with the left translation representation, `(h · f)(g) = f(h⁻¹ g)`, which is unitary.
By the uniform boundedness principle the operators `π(g)` are uniformly bounded, by `C` say, and
`v = π(g) (J v)(g)` gives `‖v‖ ≤ C ‖J v‖`. So `J` is an isomorphism onto a closed invariant subspace
of `L²(G; V)`, and `π` is equivalent to a strongly continuous unitary representation on a Hilbert
space.

For a finite-dimensional `V`, `ContRepresentation.exists_isUnitary_congr` conjugates `π` into a
unitary representation on `V` itself.

## Main definitions

* `ContRepresentation.orbitIntertwiningMap`: the orbit map `V → L²(G; V)`.

## Main results

* `ContRepresentation.exists_antilipschitzWith_orbitIntertwiningMap`: the orbit map is bounded
  below.
* `ContRepresentation.exists_equiv_isUnitary`: a strongly continuous representation of a compact
  group on a Hilbert space is equivalent to a strongly continuous unitary one.

## References

* D. Bump, *Lie Groups*, second edition, Chapter 2, for the averaged inner product
  `∫ ⟪π(g) v, π(g) w⟫ dg` in finite dimensions. The orbit map pulls the inner product of `L²(G; V)`
  back to it.
-/

public section

open MeasureTheory TauCeti
open scoped ContRepresentation NNReal

namespace ContRepresentation

universe u v w

variable {𝕜 : Type u} {G : Type v} {V : Type w} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)

section Orbit

variable [MeasurableSpace G] [BorelSpace G]

omit [CompleteSpace V] in
include hπ in
private theorem memLp_apply_inv (v : V) : MemLp (fun g ↦ π g⁻¹ v) 2 (haarProb G) :=
  ((hπ v).comp continuous_inv).memLp_of_hasCompactSupport (.of_compactSpace _)

/-- **The orbit map** of a strongly continuous representation `π` of a compact group `G` on a
Hilbert space `V`: it sends `v` to the function `g ↦ π(g⁻¹) v` in `L²(G; V)`, and intertwines `π`
with the unitary representation of `G` on `L²(G; V)` by left translations. -/
noncomputable def orbitIntertwiningMap :
    π →ⁱL lpKoopman 𝕜 V 2 (haarProb G) (fun g : G ↦ measurePreserving_smul g (haarProb G)) where
  toContinuousLinearMap := orbitLpCLM (fun g ↦ π g⁻¹) (memLp_apply_inv π hπ)
  isIntertwining' h := by
    ext v : 1
    refine Lp.ext ?_
    have h₁ := coeFn_orbitLpCLM (fun g ↦ π g⁻¹) (memLp_apply_inv π hπ) (π h v)
    have h₂ := (measurePreserving_smul h⁻¹ (haarProb G)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_orbitLpCLM (fun g ↦ π g⁻¹) (memLp_apply_inv π hπ) v)
    refine h₁.trans (.trans ?_ (coeFn_lpKoopman h _).symm)
    refine .trans (.of_forall fun g ↦ ?_) h₂.symm
    simp [← mul_apply_eq_comp, ← map_mul]

/-- The orbit map sends `v` to the function `g ↦ π(g⁻¹) v`. -/
theorem coeFn_orbitIntertwiningMap (v : V) :
    π.orbitIntertwiningMap hπ v =ᵐ[haarProb G] fun g ↦ π g⁻¹ v :=
  coeFn_orbitLpCLM (fun g ↦ π g⁻¹) (memLp_apply_inv π hπ) v

/-- **The orbit map is bounded below**: there is a constant `C` with `‖v‖ ≤ C ‖J v‖` for all `v`.
The proof takes for `C` a common bound of the operators `π(g)`; the statement asserts only that some
such constant exists. -/
theorem exists_antilipschitzWith_orbitIntertwiningMap :
    ∃ C : ℝ≥0, AntilipschitzWith C (π.orbitIntertwiningMap hπ) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_isCompact hπ isCompact_univ
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Set.mem_univ _))
  refine ⟨⟨C, hC₀⟩, (π.orbitIntertwiningMap hπ).toContinuousLinearMap.antilipschitz_of_bound
    fun v ↦ ?_⟩
  -- The constant function `v` on `G` has norm `‖v‖`, and is `π g` applied to the orbit of `v`.
  have hv : ‖Lp.const 2 (haarProb G) v‖ = ‖v‖ := by simp [Lp.norm_const']
  rw [← hv]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_const 2 (haarProb G) v, π.coeFn_orbitIntertwiningMap hπ v]
    with g h₁ h₂
  rw [h₁, ContIntertwiningMap.coe_toContinuousLinearMap, h₂, Function.const_apply]
  calc ‖v‖ = ‖π g (π g⁻¹ v)‖ := by simp [← mul_apply_eq_comp, ← map_mul]
    _ ≤ C * ‖π g⁻¹ v‖ := (π g).le_of_opNorm_le (hC g (Set.mem_univ _)) _

end Orbit

include hπ in
/-- **Unitary models.** A strongly continuous representation of a compact group on a Hilbert space
is equivalent to a strongly continuous unitary representation on a Hilbert space. The proof takes
the restriction of the left translations on `L²(G; V)` to the range of the orbit map; the statement
asserts only that some such representation exists. The Hilbert space `V` may be
infinite-dimensional. -/
theorem exists_equiv_isUnitary :
    ∃ (H : Type max v w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H) (σ : ContRepresentation 𝕜 G H),
      Nonempty (π.Equiv σ) ∧ σ.IsUnitary ∧ ∀ v, Continuous fun g ↦ σ g v := by
  borelize G
  let J := π.orbitIntertwiningMap hπ
  obtain ⟨C, hC⟩ := π.exists_antilipschitzWith_orbitIntertwiningMap hπ
  have hcl : IsClosed (Set.range J) := hC.isClosed_range J.toContinuousLinearMap.uniformContinuous
  let κ := lpKoopman 𝕜 V 2 (haarProb G) (fun g : G ↦ measurePreserving_smul g (haarProb G))
  let H := J.toContinuousLinearMap.range
  have hH : ∀ g, ∀ w ∈ H, κ g w ∈ H := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨π g v, J.isIntertwining g v⟩
  have : CompleteSpace H := hcl.completeSpace_coe
  let e : V ≃L[𝕜] H := J.toContinuousLinearMap.equivRange hC.injective hcl
  have he (v : V) : (e v : Lp V 2 (haarProb G)) = J v := by
    rw [ContinuousLinearMap.coe_equivRange]
    simp
  refine ⟨H, inferInstance, inferInstance, this, subrepresentation κ H hH,
    ⟨.mk e fun g ↦ ?_⟩, isUnitary_lpKoopman.subrepresentation _,
    continuous_subrepresentation_apply fun f ↦ continuous_lpKoopman_apply (by simp) f⟩
  ext v : 2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    coe_subrepresentation_apply, he]
  exact J.isIntertwining g v

end ContRepresentation
