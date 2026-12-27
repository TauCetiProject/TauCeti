/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell.Source
public import TauCeti.Geometry.Variational.PolynomialJet.NoetherSecond
import TauCeti.Geometry.Variational.PolynomialJet.NoetherFirst

/-!
# The gradient gauge generator and the divergence identity

For a potential Lagrangian `L` independent of the auxiliary fields, use one auxiliary
coordinate as an independent gauge parameter `χ`. The generator `δAᵢ = Dᵢ χ` has transpose
`P ↦ -∑ᵢ Dᵢ Pⁱ`. Noether's second theorem therefore identifies invariance up to a divergence
with the off-shell identity `∑ᵢ Dᵢ Eⁱ(L) = 0`.

## Main results

* `PolynomialJet.sum_totalDeriv_euler_eq_zero_iff_evolutionaryDeriv_maxwellGauge_mem_range`
  specializes Noether II to the gradient generator, for a potential Lagrangian independent
  of the auxiliary fields.
* `PolynomialJet.sum_deriv_eq_zero_of_maxwellGauge` deduces current conservation on the
  sourced equation `E(L) = J`.
* `PolynomialJet.sum_totalDeriv_euler_inl_sourcedMaxwellLagrangian` computes the off-shell
  defect of the identity after adding the coupling, without requiring metric symmetry.
* `PolynomialJet.sum_totalDeriv_euler_eq_sum_linearizationTranspose_iff_mem_range_totalDivergence`
  characterizes invariance up to a total divergence by the coupled Noether identity
  when the matter transformation is linear and homogeneous in the parameter jets
  and the density is parameter-free.
* `PolynomialJet.sum_deriv_neg_fieldEval_euler_eq_zero` gives conservation on the
  matter equations.

The parameter is auxiliary when studying the vacuum density. It is not legitimate to
treat the coupling `Jⁱ Aᵢ` itself as independent of the second group of coordinates.

## References

* G. Barnich, F. Brandt, M. Henneaux, *Local BRST cohomology in gauge theories*,
  Phys. Rep. 338 (2000), §6.6, equation (6.27).
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι β : Type*} [CommRing R] [Fintype ι]

/-- The transpose of the infinitesimal shift by the gradient of auxiliary field `b`.
The `b` component is minus the divergence. All other components are zero. -/
theorem generatorTranspose_gradient [DecidableEq β] (b : β)
    (P : ι → PolynomialJet R ι (ι ⊕ β)) (c : β) :
    generatorTranspose (fun i ↦ X (Sum.inr (Sum.inr b, Finsupp.single i 1))) P c =
      if c = b then -∑ i, totalDeriv i (P i) else 0 := by
  by_cases h : c = b <;>
    simp [generatorTranspose_apply, iteratedTotalDeriv_single, h]

/-- **Noether II for the potential.** If `L` is independent of all auxiliary fields then
`∑ᵢ Dᵢ Eⁱ(L) = 0` exactly when its variation under `δAᵢ = Dᵢ χ` is a total divergence, with
auxiliary field `b` as `χ`. Only this one parameter occurs, even for infinitely many labels. -/
theorem sum_totalDeriv_euler_eq_zero_iff_evolutionaryDeriv_maxwellGauge_mem_range
    (b : β) {L : PolynomialJet R ι (ι ⊕ β)}
    (hL : L.IsWeightedHomogeneous (parameterWeight ι ι β) 0) :
    ∑ i, totalDeriv i (euler (Sum.inl i) L) = 0 ↔
      evolutionaryDeriv (maxwellGauge (X (Sum.inr (Sum.inr b, 0)))) L ∈
        LinearMap.range (totalDivergence R ι (ι ⊕ β)) := by
  classical
  let ε : PolynomialJet R ι (ι ⊕ β) := X (Sum.inr (Sum.inr b, 0))
  let P (i : ι) := euler (Sum.inl i) L
  have hfin : Function.support (fun a ↦ maxwellGauge ε a * euler a L) ⊆
      ↑(Finset.univ.map Function.Embedding.inl : Finset (ι ⊕ β)) := by
    rintro (i | c) h
    · simp
    · simp at h
  rw [evolutionaryDeriv_mem_range_totalDivergence_iff, finsum_eq_sum_of_support_subset _ hfin,
    Finset.sum_map]
  simp only [Function.Embedding.inl_apply, maxwellGauge_inl]
  constructor
  · intro h
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ ε * P i), ?_⟩
    simp only [totalDivergence_eq_sum, Finsupp.coe_equivFunOnFinite_symm,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, P, ← Finset.mul_sum, h,
      mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rintro ⟨Θ, hΘ⟩
    have hz (i : ι) :=
      linearizationTranspose_inr_eq_zero_of_isWeightedHomogeneous_parameterWeight_zero
        (isWeightedHomogeneous_parameterWeight_euler_inl hL i) b
    have h := congrArg (euler (Sum.inr b)) hΘ.symm
    simpa [ε, map_sum, euler_mul, hz, iteratedTotalDeriv_single, euler_totalDivergence] using h

open Classical in
/-- If the potential density is gauge invariant modulo a divergence, prescribing its
Euler expression to be a current forces that current to be conserved. The derivatives of
the coordinates are specified because `L` may depend explicitly on the base variables. -/
theorem sum_deriv_eq_zero_of_maxwellGauge {B : Type*} [CommRing B] [Algebra R B]
    (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
    (x : ι → B) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (f : ι ⊕ β → B) (J : ι → B) (b : β) {L : PolynomialJet R ι (ι ⊕ β)}
    (hL : L.IsWeightedHomogeneous (parameterWeight ι ι β) 0)
    (hg : evolutionaryDeriv (maxwellGauge (X (Sum.inr (Sum.inr b, 0)))) L ∈
      LinearMap.range (totalDivergence R ι (ι ⊕ β)))
    (he : ∀ i, fieldEval δ hδ x f (euler (Sum.inl i) L) = J i) :
    ∑ i, δ i (J i) = 0 := by
  have h := congrArg (fieldEval δ hδ x f)
    ((sum_totalDeriv_euler_eq_zero_iff_evolutionaryDeriv_maxwellGauge_mem_range b hL).mpr hg)
  simp only [map_sum, ← apply_fieldEval δ hδ x _ _ (hx _), he, map_zero] at h
  exact h

section Matter

variable {α κ B : Type*} [CommRing B] [Algebra R B]

local notation "𝒫" => PolynomialJet R ι ((ι ⊕ κ) ⊕ Unit)

/-- **Coupled Noether identity.** Vary the potential by the gradient of the parameter
and the matter fields by `G`, linear and homogeneous in the parameter jets. For a
parameter-independent density `L`, its variation is a total divergence if and only if
the divergence of the potential Euler expression equals the sum of the transposes of
`Gᵃ` applied to the corresponding matter Euler expressions. -/
theorem sum_totalDeriv_euler_eq_sum_linearizationTranspose_iff_mem_range_totalDivergence
    [Fintype κ] (G : κ → 𝒫)
    (hG : ∀ a, (G a).IsWeightedHomogeneous (parameterWeight ι (ι ⊕ κ) Unit) 1)
    {L : 𝒫} (hL : L.IsWeightedHomogeneous (parameterWeight ι (ι ⊕ κ) Unit) 0) :
    (∑ i, totalDeriv i (euler (Sum.inl (Sum.inl i)) L)) =
        ∑ a, linearizationTranspose (G a) (Sum.inr ()) (euler (Sum.inl (Sum.inr a)) L) ↔
      evolutionaryDeriv (Sum.elim (Sum.elim
        (fun i ↦ X (Sum.inr (Sum.inr (), Finsupp.single i 1))) G) 0) L ∈
        LinearMap.range (totalDivergence R ι ((ι ⊕ κ) ⊕ Unit)) := by
  let U (i : ι) : 𝒫 := X (Sum.inr (Sum.inr (), Finsupp.single i 1))
  have hu (a : ι ⊕ κ) : (Sum.elim U G a).IsWeightedHomogeneous
      (parameterWeight ι (ι ⊕ κ) Unit) 1 := by
    cases a with
    | inl i =>
      simpa [U] using isWeightedHomogeneous_X R (parameterWeight ι (ι ⊕ κ) Unit)
        (Sum.inr (Sum.inr (), Finsupp.single i 1))
    | inr a => exact hG a
  have hunit (p : Unit → Prop) : (∀ b, p b) ↔ p () :=
    ⟨fun h ↦ h (), fun h b ↦ by cases b; exact h⟩
  rw [← forall_generatorTranspose_euler_eq_zero_iff_mem_range_totalDivergence hu hL, hunit]
  simp [generatorTranspose_apply, Fintype.sum_sum_type, U, iteratedTotalDeriv_single,
    neg_add_eq_zero]

-- Only finitely many of the matter labels can contribute to the first variation.
private theorem exists_finset_matter_variation (G : κ → 𝒫) (L : 𝒫)
    (hg : evolutionaryDeriv (Sum.elim (Sum.elim
      (fun i ↦ X (Sum.inr (Sum.inr (), Finsupp.single i 1))) G) 0) L ∈
        LinearMap.range (totalDivergence R ι ((ι ⊕ κ) ⊕ Unit))) :
    ∃ T : Finset κ, (∑ i, X (Sum.inr (Sum.inr (), Finsupp.single i 1)) *
        euler (Sum.inl (Sum.inl i)) L) + (∑ a ∈ T, G a * euler (Sum.inl (Sum.inr a)) L) ∈
      LinearMap.range (totalDivergence R ι ((ι ⊕ κ) ⊕ Unit)) := by
  classical
  let W := L.vars.preimage _ Sum.inr_injective.injOn
  let T := (W.image Prod.fst).preimage _ (Sum.inl_injective.comp Sum.inr_injective).injOn
  have hz (a : κ) (ha : a ∉ T) : euler (Sum.inl (Sum.inr a)) L = 0 := by
    rw [euler_eq_sum _ L ∅, Finset.sum_empty]
    exact fun I _ ↦ pderiv_eq_zero_of_notMem_vars fun hi ↦ ha (Finset.mem_preimage.mpr
      (Finset.mem_image.mpr ⟨(_, I), Finset.mem_preimage.mpr hi, rfl⟩))
  rw [evolutionaryDeriv_mem_range_totalDivergence_iff,
    finsum_eq_sum_of_support_subset _ (s := (Finset.univ.disjSum T).disjSum ∅)] at hg
  · exact ⟨T, by simpa only [Finset.sum_disjSum, Finset.sum_empty, add_zero, Sum.elim_inl,
      Sum.elim_inr] using hg⟩
  · rintro ((i | a) | b) h
    · simp
    · by_contra hne
      exact h (by simp [hz a (by simpa using hne)])
    · exact (h (by simp)).elim

/-- The one-way identity works even for nonlinear parameter dependence of the matter
variation. Applying the parameter Euler operator differentiates that variation. -/
private theorem exists_sum_totalDeriv_euler_eq_matter (G : κ → 𝒫)
    {L : 𝒫} (hL : L.IsWeightedHomogeneous (parameterWeight ι (ι ⊕ κ) Unit) 0)
    (hg : evolutionaryDeriv (Sum.elim (Sum.elim
      (fun i ↦ X (Sum.inr (Sum.inr (), Finsupp.single i 1))) G) 0) L ∈
        LinearMap.range (totalDivergence R ι ((ι ⊕ κ) ⊕ Unit))) :
    ∃ T : Finset κ, (∑ i, totalDeriv i (euler (Sum.inl (Sum.inl i)) L)) =
      ∑ a ∈ T, linearizationTranspose (G a) (Sum.inr ()) (euler (Sum.inl (Sum.inr a)) L) := by
  have hz (a : ι ⊕ κ) :=
    linearizationTranspose_inr_eq_zero_of_isWeightedHomogeneous_parameterWeight_zero
      (isWeightedHomogeneous_parameterWeight_euler_inl hL a) ()
  obtain ⟨T, Θ, hΘ⟩ := exists_finset_matter_variation G L hg
  have h := congrArg (euler (Sum.inr ())) hΘ.symm
  refine ⟨T, ?_⟩
  simpa [map_sum, euler_mul, hz, iteratedTotalDeriv_single, euler_totalDivergence,
    neg_add_eq_zero] using h

open Classical in
/-- The dynamical current `J = -E_A(L)` of a gauge invariant matter density is conserved
when the matter equations hold. The matter variation may depend nonlinearly on the
parameter jets. Neither a finite label type nor an equation for the potential is used. -/
theorem sum_deriv_neg_fieldEval_euler_eq_zero
    (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
    (x : ι → B) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (f : (ι ⊕ κ) ⊕ Unit → B) (G : κ → 𝒫)
    {L : 𝒫} (hL : L.IsWeightedHomogeneous (parameterWeight ι (ι ⊕ κ) Unit) 0)
    (hg : evolutionaryDeriv (Sum.elim (Sum.elim
      (fun i ↦ X (Sum.inr (Sum.inr (), Finsupp.single i 1))) G) 0) L ∈
        LinearMap.range (totalDivergence R ι ((ι ⊕ κ) ⊕ Unit)))
    (he : ∀ a, fieldEval δ hδ x f (euler (Sum.inl (Sum.inr a)) L) = 0) :
    ∑ i, δ i (-fieldEval δ hδ x f (euler (Sum.inl (Sum.inl i)) L)) = 0 := by
  obtain ⟨T, ht⟩ := exists_sum_totalDeriv_euler_eq_matter G hL hg
  have h := congrArg (fieldEval δ hδ x f) ht
  simp only [map_sum, ← apply_fieldEval δ hδ x f _ (hx _)] at h
  simp only [map_neg, Finset.sum_neg_distrib, h, neg_eq_zero]
  exact Finset.sum_eq_zero fun a _ ↦ fieldEval_linearizationTranspose_eq_zero
    δ hδ x hx f (G a) (Sum.inr ()) (he a)

end Matter

variable [Invertible (2 : R)]

/-- The Maxwell density uses only jet coordinates of the potential. -/
theorem isWeightedHomogeneous_parameterWeight_maxwellLagrangian (g : Matrix ι ι R) :
    (maxwellLagrangian (β := β) g).IsWeightedHomogeneous (parameterWeight ι ι β) 0 := by
  have hf (i j : ι) : (fieldStrength (R := R) (β := β) i j).IsWeightedHomogeneous
      (parameterWeight ι ι β) 0 := by
    rw [fieldStrength_def]
    apply IsWeightedHomogeneous.sub
    · simpa using isWeightedHomogeneous_X R (parameterWeight ι ι β)
        (Sum.inr (Sum.inl j, Finsupp.single i 1))
    · simpa using isWeightedHomogeneous_X R (parameterWeight ι ι β)
        (Sum.inr (Sum.inl i, Finsupp.single j 1))
  have hr (i j : ι) : (raisedFieldStrength (β := β) g i j).IsWeightedHomogeneous
      (parameterWeight ι ι β) 0 := by
    rw [raisedFieldStrength_def, ← mem_weightedHomogeneousSubmodule]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ ?_
    exact (mem_weightedHomogeneousSubmodule R _ _ _).mpr (hf a b)
  rw [maxwellLagrangian_def, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
  exact (mem_weightedHomogeneousSubmodule R _ _ _).mpr ((hf i j).mul (hr i j))

/-- The off-shell divergence of the sourced Euler expression is minus the divergence of
the external current. The vacuum identity holds even for a nonsymmetric matrix. -/
theorem sum_totalDeriv_euler_inl_sourcedMaxwellLagrangian (g : Matrix ι ι R) :
    ∑ j, totalDeriv j (euler (Sum.inl j) (sourcedMaxwellLagrangian g)) =
      -∑ j, totalDeriv j (X (Sum.inr (Sum.inr j, 0))) := by
  simp only [sourcedMaxwellLagrangian_def, map_sub, euler_inl_maxwellSourcePairing,
    Finset.sum_sub_distrib, sum_totalDeriv_euler_maxwellLagrangian, zero_sub]

end

end TauCeti.PolynomialJet
