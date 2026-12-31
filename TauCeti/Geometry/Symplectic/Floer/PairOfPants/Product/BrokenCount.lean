/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Compactification
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection

/-!
# Counting Floer pairs of pants and broken configurations by their orbits

The pair-of-pants product (`TauCeti.SymplecticForm.pairOfPantsProduct`) counts Floer pairs of pants
with given orbits `x_r` at the ends, and the failure of its compatibility with the Floer
differentials counts once-broken configurations (`TauCeti.SymplecticForm.onceBrokenCount`). This
file identifies these counts with the cardinalities of the moduli spaces of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Compactification`, in which
the orbits are read in the positive end charts.

* `TauCeti.SymplecticForm.natCard_floerPairOfPantsSpace_eq_pairOfPantsCount`: the moduli space of
  Floer pairs of pants with ends `x_r` has `TauCeti.SymplecticForm.pairOfPantsCount` elements.
* `TauCeti.SymplecticForm.natCard_sigma_prod_connectingModuliSpace_eq_onceBrokenCount`: the pairs of
  a configuration, counted by its orbits, and a connecting trajectory broken off at an end are
  counted by `TauCeti.SymplecticForm.onceBrokenCount`. A trajectory at the output end is reflected,
  since the positive end chart reverses that end.
* `TauCeti.SymplecticForm.natCard_brokenPairOfPantsSpace_eq_onceBrokenCount`: the case of
  once-broken pairs of pants.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and its compatibility with the differential.
-/

public section

open Filter Function Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Count

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- The elements of the moduli space of Floer pairs of pants whose ends are the orbits `x_r`, read
in the positive end charts, are, as maps on `S`, the restrictions of the Floer pairs of pants with
ends `x_r`. -/
theorem coe_image_floerPairOfPantsSpace_eq (X : ∀ r, ω.periodicOrbitsIn (H r) B) :
    DFunLike.coe '' ω.floerPairOfPantsSpace K J H B (fun r t ↦ (X r).val (r.endSign * t)) =
      thricePuncturedSphereReal.domRestrict ''
        ω.floerPairsOfPantsWithEnds K J positiveEndChart X := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨u, hu, h⟩ := mem_floerPairOfPantsSpace.1 hf
    exact ⟨u, mem_floerPairsOfPantsWithEnds_positiveEndChart.2 h, funext fun z ↦ (hu z).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have h := mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hu
    have hc := (contDiffOn_one_of_mem_floerPairsOfPants h.1.choose_spec).continuousOn
    exact ⟨⟨_, continuousOn_iff_continuous_domRestrict.1 hc⟩,
      mem_floerPairOfPantsSpace.2 ⟨u, fun _ ↦ rfl, h⟩, rfl⟩

/-- The moduli space of Floer pairs of pants whose ends are the orbits `x_r`, read in the positive
end charts, has as many elements as `TauCeti.SymplecticForm.pairOfPantsCount` counts. -/
theorem natCard_floerPairOfPantsSpace_eq_pairOfPantsCount
    (X : ∀ r, ω.periodicOrbitsIn (H r) B) :
    Nat.card (ω.floerPairOfPantsSpace K J H B fun r t ↦ (X r).val (r.endSign * t)) =
      ω.pairOfPantsCount K J positiveEndChart (X zero) (X one) (X inf) := by
  rw [Nat.card_coe_set_eq, ← ncard_image_of_injective _ (DFunLike.coe_injective
    (F := C(thricePuncturedSphereReal, V))), coe_image_floerPairOfPantsSpace_eq,
    pairOfPantsCount_def]
  congr! 3
  exact funext fun r ↦ by cases r <;> rfl

/-- A connecting trajectory of the end data in the positive end chart is a connecting trajectory of
the data at the end, for an input, and the reflection of one in the other direction, for the
output. -/
theorem isConnectingTrajectory_of_positiveEndHamiltonian {r : Puncture}
    (hH : Periodic (H r) 1) {x y : ℝ → V} {v : ℝ × ℝ → V}
    (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (fun t ↦ Je r (r.endSign * t)) B
      (fun t ↦ x (r.endSign * t)) (fun t ↦ y (r.endSign * t)) v) :
    (r.endSign = 1 → ω.IsConnectingTrajectory (H r) (Je r) B x y v) ∧
      (r.endSign = -1 → ω.IsConnectingTrajectory (H r) (Je r) B y x fun z ↦ v (-z)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isConnectingTrajectory_comp_neg_iff hH).1 ?_⟩
  · simpa only [positiveEndHamiltonian_of_endSign_eq_one H h, h, one_mul] using hv
  · simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H h, h, neg_one_mul, neg_neg] using hv

/-- The connecting trajectories modulo translation of the end data in the positive end chart are as
many as those of the data at the end, in the same direction for an input and in the other direction
for the output. -/
private theorem natCard_connectingModuliSpace_positiveEndHamiltonian {r : Puncture}
    (hH : Periodic (H r) 1) (x y : ℝ → V) :
    (r.endSign = 1 → Nat.card (ω.ConnectingModuliSpace (positiveEndHamiltonian H r)
        (fun t ↦ Je r (r.endSign * t)) B (fun t ↦ x (r.endSign * t)) fun t ↦ y (r.endSign * t)) =
      Nat.card (ω.ConnectingModuliSpace (H r) (Je r) B x y)) ∧
    (r.endSign = -1 → Nat.card (ω.ConnectingModuliSpace (positiveEndHamiltonian H r)
        (fun t ↦ Je r (r.endSign * t)) B (fun t ↦ x (r.endSign * t)) fun t ↦ y (r.endSign * t)) =
      Nat.card (ω.ConnectingModuliSpace (H r) (Je r) B y x)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [positiveEndHamiltonian_of_endSign_eq_one H h, h, one_mul]
  · simp only [positiveEndHamiltonian_of_endSign_eq_neg_one H h, h, neg_one_mul,
      natCard_connectingModuliSpace_comp_neg hH]

variable [∀ r, Fintype (ω.periodicOrbitsIn (H r) B)]
  [∀ r, DecidableEq (ω.periodicOrbitsIn (H r) B)]

/-- The number of pairs of a configuration and a trajectory broken off, as a sum over the end and
the orbit at which they are broken. -/
private theorem natCard_sigma_prod_connectingModuliSpace_eq_sum
    {Je' : Puncture → ℝ → V → AlmostComplexStructure V} {N : Puncture → (ℝ → V) → Type*}
    (X : ∀ r, ω.periodicOrbitsIn (H r) B)
    [Finite (Σ (q : Puncture) (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧
      y ≠ fun t ↦ (X q).val (q.endSign * t)}), N q y × ω.ConnectingModuliSpace
        (positiveEndHamiltonian H q) (Je' q) B y fun t ↦ (X q).val (q.endSign * t))] :
    Nat.card (Σ (q : Puncture) (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧
      y ≠ fun t ↦ (X q).val (q.endSign * t)}), N q y × ω.ConnectingModuliSpace
        (positiveEndHamiltonian H q) (Je' q) B y fun t ↦ (X q).val (q.endSign * t)) =
      ∑ q, ∑ w with w ≠ X q, Nat.card (N q fun t ↦ w.val (q.endSign * t)) *
        Nat.card (ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je' q) B
          (fun t ↦ w.val (q.endSign * t)) fun t ↦ (X q).val (q.endSign * t)) := by
  set x : Puncture → ℝ → V := fun r t ↦ (X r).val (r.endSign * t)
  let β (q : Puncture) (y : ℝ → V) :=
    N q y × ω.ConnectingModuliSpace (positiveEndHamiltonian H q) (Je' q) B y (x q)
  have h₁ (q : Puncture) : Finite (Σ y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B
      ∧ y ≠ x q}, β q y) :=
    .of_injective (fun p ↦ (⟨q, p⟩ : Σ (q : Puncture) (y : {y // y ∈ ω.periodicOrbitsIn
      (positiveEndHamiltonian H q) B ∧ y ≠ x q}), β q y)) fun _ _ h ↦
        eq_of_heq (Sigma.mk.inj h).2
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  -- The orbits at which the pair can break at the end `q` are the orbits of `H_q` other than `x_q`.
  let e : {w : ω.periodicOrbitsIn (H q) B // w ≠ X q} ≃
      {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧ y ≠ x q} :=
    ((positiveEndOrbitEquiv q).subtypeEquiv (q := fun y ↦ y.val ≠ x q) fun w ↦ by
      simp only [x]
      rw [← coe_positiveEndOrbitEquiv_apply q (X q), Ne, Ne, Subtype.val_inj,
        (positiveEndOrbitEquiv q).injective.eq_iff]).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ ω.periodicOrbitsIn _ B) (· ≠ x q))
  have he (w) : (e w).val = fun t ↦ w.val.val (q.endSign * t) := by
    simp only [e, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
      Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, coe_positiveEndOrbitEquiv_apply]
  have h₂ : Finite (Σ w, β q (e w)) :=
    .of_equiv _ (Equiv.sigmaCongrLeft (β := fun y ↦ β q y.val) e).symm
  have h₃ (w) : Finite (β q (e w)) :=
    .of_injective (fun p ↦ (⟨w, p⟩ : Σ w, β q (e w))) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  rw [← Nat.card_congr (Equiv.sigmaCongrLeft (β := fun y ↦ β q y.val) e), Nat.card_sigma,
    Finset.sum_subtype _ (p := (· ≠ X q)) (by simp)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Nat.card_prod, he]

/-- **Broken configurations are counted by the once-broken count.** Let `X` be orbits in `B` of the
one-periodic Hamiltonians `H_r` at the ends, and let `N q y` be sets of configurations, for an end
`q` and an orbit `y` there, read in the positive end chart. Let `c` count them: for an orbit `w` in
`B` at the end `q`, the set `N q w` has `c x' y' z'` elements, where `(x', y', z')` are the orbits
`X` with `w` in place of `X_q`. Suppose that there are finitely many pairs of a member of some
`N q w` with `w ≠ X_q` and a connecting trajectory modulo translation from `w` to `X_q`, for the end
data read in the positive end chart. Then their number is `TauCeti.SymplecticForm.onceBrokenCount`
for `c`. There a trajectory at the output end has the other direction, since the positive end chart
reverses that end. -/
theorem natCard_sigma_prod_connectingModuliSpace_eq_onceBrokenCount (hH : ∀ q, Periodic (H q) 1)
    {N : Puncture → (ℝ → V) → Type*}
    {c : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ} (X : ∀ r, ω.periodicOrbitsIn (H r) B)
    (hN : ∀ q w, Nat.card (N q fun t ↦ w.val (q.endSign * t)) =
      c (update X q w zero) (update X q w one) (update X q w inf))
    [Finite (Σ (q : Puncture) (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧
      y ≠ fun t ↦ (X q).val (q.endSign * t)}), N q y × ω.ConnectingModuliSpace
        (positiveEndHamiltonian H q) (fun t ↦ Je q (q.endSign * t)) B y
          fun t ↦ (X q).val (q.endSign * t))] :
    Nat.card (Σ (q : Puncture) (y : {y // y ∈ ω.periodicOrbitsIn (positiveEndHamiltonian H q) B ∧
      y ≠ fun t ↦ (X q).val (q.endSign * t)}), N q y × ω.ConnectingModuliSpace
        (positiveEndHamiltonian H q) (fun t ↦ Je q (q.endSign * t)) B y
          fun t ↦ (X q).val (q.endSign * t)) =
      ω.onceBrokenCount Je c (X zero) (X one) (X inf) := by
  have hsum := natCard_sigma_prod_connectingModuliSpace_eq_sum
    (Je' := fun r t ↦ Je r (r.endSign * t)) (N := N) X
  rw [hsum, Puncture.sum_univ, onceBrokenCount_def, add_comm]
  refine congrArg₂ _ (Finset.sum_congr (by simp only [ne_comm]) fun w _ ↦ ?_) (congrArg₂ _
    (Finset.sum_congr rfl fun w _ ↦ ?_) (Finset.sum_congr rfl fun w _ ↦ ?_))
  · rw [mul_comm, hN, (natCard_connectingModuliSpace_positiveEndHamiltonian (hH inf) _ _).2
      endSign_inf]
    simp
  · rw [hN, (natCard_connectingModuliSpace_positiveEndHamiltonian (hH zero) _ _).1 endSign_zero]
    simp
  · rw [hN, (natCard_connectingModuliSpace_positiveEndHamiltonian (hH one) _ _).1 endSign_one]
    simp

/-- **The once-broken pairs of pants are those counted by the failure of the Leibniz rule.** For
one-periodic Hamiltonians `H_r` at the ends and orbits `x`, `y` and `z` in `B` of `H_0`, `H_1` and
`H_∞`, suppose that there are finitely many once-broken Floer pairs of pants in `B` for the end
structures `t ↦ J_r(±t)` whose asymptotic orbits, read in the positive end charts, are `t ↦ x(t)`,
`t ↦ y(t)` and `t ↦ z(-t)`; the sign is that of the end, `+` at the inputs and `-` at the output.
Then their number is `TauCeti.SymplecticForm.onceBrokenCount`, the sum over the three ends and the
intermediate orbits of the products of the numbers of pairs of pants and of connecting trajectories
of `(H_r, J_r)`. For regular data and
`deg x + deg y = deg z + dim_ℂ F + 1` there are finitely many, by
`TauCeti.SymplecticForm.finite_brokenPairOfPantsSpace`. -/
theorem natCard_brokenPairOfPantsSpace_eq_onceBrokenCount (hH : ∀ q, Periodic (H q) 1)
    (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
    (z : ω.periodicOrbitsIn (H inf) B)
    [Finite (ω.BrokenPairOfPantsSpace K J H (fun r t ↦ Je r (r.endSign * t)) B fun r t ↦
      (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t))] :
    Nat.card (ω.BrokenPairOfPantsSpace K J H (fun r t ↦ Je r (r.endSign * t)) B fun r t ↦
        (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t)) =
      ω.onceBrokenCount Je (ω.pairOfPantsCount K J positiveEndChart) x y z :=
  natCard_sigma_prod_connectingModuliSpace_eq_onceBrokenCount
    (N := fun q w ↦ ω.floerPairOfPantsSpace K J H B (update (fun r t ↦
      (Puncture.rec x y z r : ω.periodicOrbitsIn (H r) B).val (r.endSign * t)) q w)) hH
    (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) fun q w ↦ by
      rw [update_comp_endSign_mul, natCard_floerPairOfPantsSpace_eq_pairOfPantsCount]

end Count

end TauCeti.SymplecticForm
