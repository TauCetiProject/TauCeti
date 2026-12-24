/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Electromagnetic.Source
public import TauCeti.Geometry.Variational.PolynomialJet.NoetherSecond
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Geometry.Variational.PolynomialJet.FieldDegree
import TauCeti.Geometry.Variational.PolynomialJet.NoetherFirst

/-!
# The gradient gauge generator and the divergence identity

For a potential Lagrangian `L` independent of the auxiliary fields, use one auxiliary
coordinate as an independent gauge parameter `χ`. The generator `δAᵢ = Dᵢ χ` has transpose
`P ↦ -∑ᵢ Dᵢ Pⁱ`. Noether's second theorem therefore identifies invariance up to a divergence
with the off-shell identity `∑ᵢ Dᵢ Eⁱ(L) = 0`.

## Main results

* `PolynomialJet.sum_totalDeriv_euler_eq_zero_iff_maxwellGauge` specializes Noether II to
  the gradient generator, for any potential Lagrangian in the joint algebra of potentials
  and external currents.
* `PolynomialJet.sum_deriv_eq_zero_of_maxwellGauge` deduces current conservation on the
  sourced equation `E(L) = J`.
* `PolynomialJet.sum_totalDeriv_euler_inl_sourcedMaxwellLagrangian` computes the off-shell
  defect of the identity after adding the coupling, without requiring metric symmetry.
* `PolynomialJet.sum_totalDeriv_euler_eq_matter_iff` and
  `PolynomialJet.sum_deriv_matterCurrent_eq_zero` treat dynamical matter separately. The
  divergence is controlled by the matter equations through the full generator transpose.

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

/-- **Noether II for the potential.** Choose auxiliary field `b` for the formal gauge
parameter. The potential density is independent of all auxiliary fields. -/
theorem sum_totalDeriv_euler_eq_zero_iff_maxwellGauge (b : ι)
    {L : PolynomialJet R ι (ι ⊕ ι)} (hL : L.IsWeightedHomogeneous (parameterWeight ι ι ι) 0) :
    ∑ i, totalDeriv i (euler (Sum.inl i) L) = 0 ↔
      evolutionaryDeriv (maxwellGauge (X (Sum.inr (Sum.inr b, 0)))) L ∈
        LinearMap.range (totalDivergence R ι (ι ⊕ ι)) := by
  classical
  let G (i : ι) : PolynomialJet R ι (ι ⊕ ι) := X (Sum.inr (Sum.inr b, Finsupp.single i 1))
  have hG (i : ι) : (G i).IsWeightedHomogeneous (parameterWeight ι ι ι) 1 := by
    simpa [G] using isWeightedHomogeneous_X R (parameterWeight ι ι ι)
      (Sum.inr (Sum.inr b, Finsupp.single i 1))
  have he : maxwellGauge (X (Sum.inr (Sum.inr b, 0))) = Sum.elim G 0 := by
    funext a
    cases a <;> simp [G]
  rw [he, ← forall_generatorTranspose_euler_eq_zero_iff_mem_range_totalDivergence hG hL]
  simp [G, generatorTranspose_gradient]

open Classical in
/-- If the potential density is gauge invariant modulo a divergence, prescribing its
Euler expression to be a current forces that current to be conserved. The derivatives of
the coordinates are specified because `L` may depend explicitly on the base variables. -/
theorem sum_deriv_eq_zero_of_maxwellGauge {B : Type*} [CommRing B] [Algebra R B]
    (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
    (x : ι → B) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (A J : ι → B) (b : ι) {L : PolynomialJet R ι (ι ⊕ ι)}
    (hL : L.IsWeightedHomogeneous (parameterWeight ι ι ι) 0)
    (hg : evolutionaryDeriv (maxwellGauge (X (Sum.inr (Sum.inr b, 0)))) L ∈
      LinearMap.range (totalDivergence R ι (ι ⊕ ι)))
    (he : ∀ i, fieldEval δ hδ x (Sum.elim A J) (euler (Sum.inl i) L) = J i) :
    ∑ i, δ i (J i) = 0 := by
  have h := congrArg (fieldEval δ hδ x (Sum.elim A J))
    ((sum_totalDeriv_euler_eq_zero_iff_maxwellGauge b hL).mpr hg)
  simp only [map_sum, ← apply_fieldEval δ hδ x _ _ (hx _), he, map_zero] at h
  exact h

section Matter

variable {α κ B : Type*} [CommRing B] [Algebra R B]

open Classical in
/-- Evaluating a formal transpose on a field solution gives zero. This applies to
generators involving derivatives of the gauge parameter of arbitrary finite order. -/
theorem fieldEval_linearizationTranspose_eq_zero
    (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
    (x : ι → B) (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) (f : α → B)
    (G : PolynomialJet R ι α) (a : α) {F : PolynomialJet R ι α}
    (hF : fieldEval δ hδ x f F = 0) :
    fieldEval δ hδ x f (linearizationTranspose G a F) = 0 := by
  have hd (I : ι →₀ ℕ) (p : PolynomialJet R ι α) (hp : fieldEval δ hδ x f p = 0) :
      fieldEval δ hδ x f (iteratedTotalDeriv I p) = 0 := by
    induction I using Finsupp.induction_add_single_one with
    | zero => simpa using hp
    | add_single_one i I ih =>
      rw [iteratedTotalDeriv_add_single_one, ← apply_fieldEval δ hδ x f i (hx i), ih, map_zero]
  let T : Finset (ι →₀ ℕ) := G.vars.preimage _ (injective_field a).injOn
  rw [linearizationTranspose_eq_sum G a F T fun I hI ↦
    pderiv_eq_zero_of_notMem_vars (by simpa [T] using hI), map_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [map_smul, hd _ _ (by rw [map_mul, hF, mul_zero]), smul_zero]

local notation "𝒫" => PolynomialJet R ι ((ι ⊕ κ) ⊕ Unit)

/-- **Coupled Noether identity.** A gauge transformation acts on the potential by a
gradient and on matter by `G`. For a gauge invariant matter density the divergence of
its potential Euler expression is the transpose of `G` on the matter Euler expressions.
This right hand side need not vanish off shell. -/
theorem sum_totalDeriv_euler_eq_matter_iff [Fintype κ] (G : κ → 𝒫)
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
  have hz (a : ι ⊕ κ) : linearizationTranspose (euler (Sum.inl a) L) (Sum.inr ()) = 0 := by
    apply linearizationTranspose_inr_eq_zero_of_isWeightedHomogeneous_parameterWeight_zero
    rw [parameterWeight_eq_sumElim] at hL ⊢
    exact isWeightedHomogeneous_sumElim_euler (Sum.elim 0 1) (Sum.inl a)
      (by rwa [Sum.elim_inl, Pi.zero_apply, add_zero])
  obtain ⟨T, Θ, hΘ⟩ := exists_finset_matter_variation G L hg
  have h := congrArg (euler (Sum.inr ())) hΘ.symm
  refine ⟨T, ?_⟩
  simpa [map_sum, euler_mul, hz, iteratedTotalDeriv_single, euler_totalDivergence,
    neg_add_eq_zero] using h

open Classical in
/-- The dynamical current `J = -E_A(L)` of a gauge invariant matter density is conserved
when the matter equations hold. The matter variation may depend nonlinearly on the
parameter jets. Neither a finite label type nor an equation for the potential is used. -/
theorem sum_deriv_matterCurrent_eq_zero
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
the external current. Noether II applies to the vacuum term even for a nonsymmetric matrix. -/
theorem sum_totalDeriv_euler_inl_sourcedMaxwellLagrangian (g : Matrix ι ι R) :
    ∑ j, totalDeriv j (euler (Sum.inl j) (sourcedMaxwellLagrangian g)) =
      -∑ j, totalDeriv j (X (Sum.inr (Sum.inr j, 0))) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨b⟩ := h
    have hid := (sum_totalDeriv_euler_eq_zero_iff_maxwellGauge b
      (isWeightedHomogeneous_parameterWeight_maxwellLagrangian g)).mpr
      ⟨0, by rw [map_zero, evolutionaryDeriv_maxwellGauge_maxwellLagrangian]⟩
    simp only [sourcedMaxwellLagrangian_def, map_sub, euler_inl_maxwellSourcePairing,
      Finset.sum_sub_distrib, hid, zero_sub]

end

end TauCeti.PolynomialJet
