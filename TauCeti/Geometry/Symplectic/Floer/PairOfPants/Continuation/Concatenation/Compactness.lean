/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Concatenation.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Concatenation.Energy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Concatenation.Limit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Convergence

/-!
# Breaking of pairs of pants with a long continuation cylinder at an end

Let `(K, J)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, with data `(G_r, J_r)` at the
ends, and let `(D, J')` be a homotopy of Floer data on the cylinder from the datum of the end `q`
to another datum `(H_q, J⁺)`. The concatenation of these data with a neck of length about `2R` is
again a Floer datum on `S` (`TauCeti.Floer.endConcatPerturbation`, `TauCeti.Floer.endConcat`), with
the end Hamiltonians `H_r`, where `H_r = G_r` for `r ≠ q`. The pairs of pants for it, for a fixed
`R`, are those counted by a pair-of-pants product for the `H_r`.

This file describes the limits of such pairs of pants `u_n` with fixed ends `x_r` when `R_n → ∞`.
A subsequence converges on `S` to a pair of pants for `(K, J)`, and on the cylinder centred at the
height `2R_n` of the end `q` to a solution of the continuation equation of `(D, J')`. The ends of
the two limits are joined to each other, and to the `x_r`, by finite chains of connecting
trajectories of the end data, along each of which the action increases strictly. When no chain can
occur, for instance for reasons of index, the limit is a pair of pants and a continuation cylinder
with a common end. These pairs are what the composition of the product for `(K, J)` with the
continuation map of `(D, J')` counts.

The ends are read in the positive end charts, in which the end `r` has the Hamiltonian
`TauCeti.Floer.positiveEndHamiltonian` and its orbits correspond to those of `H_r` by
`TauCeti.SymplecticForm.positiveEndOrbitEquiv`. So one statement covers both the inputs and the
output of the product.

## Main results

* `TauCeti.SymplecticForm.exists_subseq_tendsto_of_mem_floerPairsOfPantsWithEnds_endConcat`: the
  limits on the two pieces and the chains of trajectories between them.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on compactness when a cylindrical neck of a surface is stretched, and the
  compatibility of the operations with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the convergence of sequences of trajectories to broken trajectories.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V} {q : Puncture} {K : ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {D : ℝ × ℝ → V → ℝ}
  {Jc : ℝ × ℝ → V → AlmostComplexStructure V} {G H : Puncture → ℝ → V → ℝ}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {Jp : ℝ → V → AlmostComplexStructure V}
  {T₀ S : ℝ} {w₀ : ℝ × ℝ → V}

section Chain

/-- **Chains at an end without a cylinder.** On an end `r ≠ q` the concatenated data do not depend
on `R`. So if Floer pairs of pants for them converge to a pair of pants `v` for `(K, J)`, the end
`y` of `v` at `r` and their common end `x` are joined by a chain of connecting trajectories. -/
private theorem reflTransGen_of_ne {r : Puncture} (hr : r ≠ q)
    (hKG : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = G r (r.endCoord w).im x • r.endAngularForm w) (hG : Periodic (G r) 1)
    (hGH : H r = G r) (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hB : IsCompact B) (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian G r)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian G r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian G r) hL 0 1) (y 0))
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hPs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦
      endConcatPerturbation q K D (R n) (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hPt : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦
      endConcatPerturbation q K D (R n) (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hPJ : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × V ↦
      (endConcat q J Jc (R n) p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ)) {E E₀ : ℝ} {a b : Puncture → ℝ}
    {u : ℕ → ℝ × ℝ → V} {x y : ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPants (endConcatPerturbation q K D (R n))
      (endConcat q J Jc (R n)) H B E a)
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart r) (s, t)) x atTop)
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J G B E₀ b)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal)
    (hvy : TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection (positiveEndHamiltonian G r) (Je r) B)
      y x := by
  revert hL hnd
  rw [← positiveEndHamiltonian_congr hGH]
  intro hL hnd
  -- The data `(K, J)` and the concatenations form one family with the same end at `r`.
  refine reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants (Q := Option ℕ)
    (K := fun c ↦ c.elim K fun n ↦ endConcatPerturbation q K D (R n))
    (J := fun c ↦ c.elim J fun n ↦ endConcat q J Jc (R n)) (T₀ := max T₀ 1) (c := some)
    (c₀ := none) (Option.forall.2 ⟨fun w x hw ↦ ?_, fun n w x hw ↦ ?_⟩) (hGH ▸ hG) hB
    (forall_apply_of_forall_positiveEndChart_eq _ hJt hJe)
    (Option.forall.2 ⟨fun ζ hζ ↦ hJe ζ ((le_max_left _ _).trans hζ), fun n ζ hζ ↦ ?_⟩) hL hnd
    (Option.forall.2 ⟨hKs, hPs⟩) (Option.forall.2 ⟨hKt, hPt⟩) (Option.forall.2 ⟨hJ, hPJ⟩) hu
    hGH.symm hv huv hduv hux hvy
  · exact hGH ▸ hKG w x ((le_max_left _ _).trans hw)
  · obtain ⟨hw, hw₁⟩ := max_le_iff.1 hw
    simp only [Option.elim_some]
    rw [endConcatPerturbation_of_lt ((endSign_mul_re_endCoord_nonpos hr
      (by linarith)).trans_lt (hR n)), hKG w x hw, hGH]
  · obtain ⟨hζ, hζ₁⟩ := max_le_iff.1 hζ
    simp only [Option.elim_some]
    rw [endConcat_positiveEndChart_of_ne hr (hR n) (by linarith), hJe ζ hζ]

section Cylinder

variable
  (hD : ContDiff ℝ (⊤ : ℕ∞) (uncurry D))
  (hJc : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (Jc p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hDper : ∀ s t, D (s, t + 1) = D (s, t)) (hJcper : ∀ s t, Jc (s, t + 1) = Jc (s, t))
  (hcyl : IsCylindricalNearEnds Jc (fun _ _ ↦ 0) D (Je q) Jp (positiveEndHamiltonian G q)
    (positiveEndHamiltonian H q) S w₀) (hB : IsCompact B)
  (hJct : ∀ z, ∀ x ∈ B, ω.Tames (Jc z x)) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
  (hRT : ∀ n, max T₀ 0 < R n) (hRS : ∀ n, |S| < R n) {E : ℝ} {u : ℕ → ℝ × ℝ → V}
  (hneck : ∀ (n : ℕ) {T : Set ℝ}, IsOpen T → (∀ s ∈ T, max T₀ 0 < s + 2 * R n) →
    ∀ {H₁ : ℝ → V → ℝ} {J₁ : ℝ → V → AlmostComplexStructure V},
    (∀ ζ : ℝ × ℝ, ζ.1 ∈ T → D ζ = H₁ ζ.2) → (∀ ζ : ℝ × ℝ, ζ.1 ∈ T → Jc ζ = J₁ ζ.2) →
    ω.IsFloerNeck H₁ J₁ B E T fun ζ ↦ u n (positiveEndChart q (ζ + (2 * R n, 0))))
  (hu : ∀ n, ContDiffOn ℝ 1 (u n) thricePuncturedSphereReal) {v : ℝ × ℝ → V}
  (hv : v ∈ ω.floerCylinderSet Jc (fun _ _ ↦ 0) D B E)
  (hwv : TendstoLocallyUniformly (fun n ζ ↦ u n (positiveEndChart q (ζ + (2 * R n, 0)))) v atTop)
  (hdwv : TendstoLocallyUniformly (fun n ↦ fderiv ℝ fun ζ ↦
    u n (positiveEndChart q (ζ + (2 * R n, 0)))) (fderiv ℝ v) atTop)

include hR hRT hu hv hwv hdwv in
/-- At every height the loops of the translated pairs of pants converge to those of the cylinder in
the limit, with their actions. -/
private theorem tendsto_translate {H₁ : ℝ → V → ℝ} (hH₁ : Continuous (uncurry H₁)) (s : ℝ) :
    Tendsto (fun n ↦ u n (positiveEndChart q ((s, 0) + (2 * R n, 0)))) atTop (𝓝 (v (s, 0))) ∧
      Tendsto (fun n ↦ ω.hamiltonianAction H₁ fun t ↦
        u n (positiveEndChart q ((s, t) + (2 * R n, 0)))) atTop
        (𝓝 (ω.hamiltonianAction H₁ fun t ↦ v (s, t))) := by
  have hd : (fun n ↦ fderiv ℝ fun ζ ↦ u n (positiveEndChart q (ζ + (2 * R n, 0)))) =
      fun n z ↦ fderiv ℝ (u n ∘ positiveEndChart q) (z + (2 * R n, 0)) :=
    funext fun n ↦ funext fun z ↦ fderiv_comp_add_right (f := u n ∘ positiveEndChart q) _
  have h := ω.tendsto_hamiltonianAction_comp_add hH₁ (w := fun n ↦ u n ∘ positiveEndChart q)
    (s := s) (c := fun n ↦ 2 * R n) ?_ (contDiff_of_mem_floerCylinderSet hv) hwv (hd ▸ hdwv)
  · exact ⟨hwv.tendsto_at (s, 0), by simpa using h⟩
  · filter_upwards [hR.eventually_ge_atTop (1 - s)] with n hn
    refine (hu n).comp (contDiff_positiveEndChart q 1).contDiffOn fun ζ hζ ↦
      positiveEndChart_mem_thricePuncturedSphereReal ?_
    linarith [hζ.1.1, (le_max_right _ _).trans_lt (hRT n)]

include hD hJc hDper hJcper hcyl hB hJct hR hRT hRS hneck hu hv hwv hdwv in
/-- **Chains beyond the cylinder.** The positive end `z` of the cylinder in the limit and the common
end `x` at `q` of the pairs of pants are joined by a chain of connecting trajectories. -/
private theorem reflTransGen_atTop {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) hL 0 1) (y 0)) {x : ℝ → V}
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart q) (s, t)) x atTop)
    {z : ω.periodicOrbitsIn (positiveEndHamiltonian H q) B}
    (hvz : TendstoUniformly (fun s t ↦ v (s, t)) z.val atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection (positiveEndHamiltonian H q) Jp B)
      z.val x := by
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJc hD
  have hlim (s : ℝ) := tendsto_translate (ω := ω) hR hRT hu hv hwv hdwv hHp.continuous s
  refine reflTransGen_isActionIncreasingConnection_of_tendsto (a := S) hHp
    (hcyl.periodic_hamiltonian_pos hDper) hJp (hcyl.periodic_almostComplex_pos hJcper) hB
    (hcyl.tames_almostComplex_pos hJct) hL hnd
    (fun n ↦ ⟨hneck n isOpen_Ioi (fun s hs ↦ ?_)
      (fun ζ hζ ↦ hcyl.hamiltonianT_eq_of_le ζ (mem_Ioi.1 hζ).le)
      fun ζ hζ ↦ hcyl.almostComplex_eq_of_le ζ (mem_Ioi.1 hζ).le, ?_⟩)
    (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z) (periodicOrbitsIn.apply_mem z)
    (fun s _ ↦ (hlim s).1) (fun s _ ↦ (hlim s).2) (hvz.tendsto_at 0)
    (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hD hJc (fun _ _ ↦ rfl)
      hDper hB hJct hHp hv (periodicOrbitsIn.hasDerivAt z) hvz)
  · linarith [mem_Ioi.1 hs, hRT n, (abs_lt.1 (hRS n)).1]
  · intro W hW
    refine ((tendsto_atTop_add_const_right _ (2 * R n) tendsto_id).eventually
      (hux n W hW)).mono fun s hs t ↦ ?_
    simpa using hs t

include hcyl hneck in
/-- The neck centred at the height `R`, cut off below a height `S₁` above which the data are those
of the end and, in the translated end chart, symmetrically those of the homotopy for `s ≤ -S`. -/
private theorem isFloerNeck_indicator_comp_positiveEndChart {S₁ : ℝ} (hS₁T : max T₀ 0 ≤ S₁)
    (hS₁S : S ≤ S₁) (n : ℕ) : ω.IsFloerNeck (positiveEndHamiltonian G q) (Je q) B E
      (Ioo (S₁ - R n) (R n - S₁)) fun ζ ↦
        (Ioi S₁ ×ˢ univ).indicator (u n ∘ positiveEndChart q) (ζ + (R n, 0)) := by
  have h := (hneck n (T := Ioo (max T₀ 0 - 2 * R n) (-S)) isOpen_Ioo
    (fun s hs ↦ by linarith [hs.1])
    (fun ζ hζ ↦ hcyl.hamiltonianT_eq_of_le_neg ζ hζ.2.le)
    fun ζ hζ ↦ hcyl.almostComplex_eq_of_le_neg ζ hζ.2.le).comp_add_right (-R n)
  refine (h.mono subset_rfl le_rfl fun s hs ↦ ⟨?_, ?_⟩).congr isOpen_Ioo fun ζ hζ ↦ ?_
  · linarith [hs.1]
  · linarith [hs.2]
  · rw [indicator_of_mem (mem_prod.2 ⟨by simpa [sub_lt_iff_lt_add] using hζ.1.1, mem_univ _⟩),
      comp_apply]
    exact congrArg (fun p ↦ u n (positiveEndChart q p))
      (Prod.ext (by simp only [Prod.fst_add]; ring) (by simp))

include hD hJc hDper hJcper hcyl hB hJct hR hRT hneck hu hv hwv hdwv in
/-- **Chains on the neck.** The end `y` at `q` of the limit `v₀` on the pair of pants and the
negative end `z` of the cylinder in the limit are joined by a chain of connecting trajectories. -/
private theorem reflTransGen_neck {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian G q)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian G q) hL 0 1) (y 0))
    {v₀ : ℝ × ℝ → V} (hv₀ : ContDiffOn ℝ 1 v₀ thricePuncturedSphereReal)
    (huv : TendstoLocallyUniformlyOn u v₀ atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v₀) atTop
      thricePuncturedSphereReal) {y z : ω.periodicOrbitsIn (positiveEndHamiltonian G q) B}
    (hvy : TendstoUniformly (fun s t ↦ (v₀ ∘ positiveEndChart q) (s, t)) y.val atTop)
    (hAvy : Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian G q)
      (fun t ↦ (v₀ ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian G q) y.val)))
    (hvz : TendstoUniformly (fun s t ↦ v (s, t)) z.val atBot) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection (positiveEndHamiltonian G q) (Je q) B)
      y.val z.val := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJc hD
  have hlim (s : ℝ) := tendsto_translate (ω := ω) hR hRT hu hv hwv hdwv hHm.continuous s
  set S₁ := max (max T₀ 0) S
  have hS₁T : max T₀ 0 ≤ S₁ := le_max_left _ _
  have hS₁S : S ≤ S₁ := le_max_right _ _
  have h0S₁ : 0 ≤ S₁ := (le_max_right _ _).trans hS₁T
  have hlim₀ {s : ℝ} (hs : 0 < s) :=
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hHm.continuous
      isOpen_thricePuncturedSphereReal hv₀ (.of_forall hu) huv hduv
      (O := Ioi 0 ×ˢ univ) (isOpen_Ioi.prod isOpen_univ)
      (contDiff_positiveEndChart q 1).contDiffOn
      (fun z hz ↦ positiveEndChart_mem_thricePuncturedSphereReal hz.1)
      fun t _ ↦ ⟨hs, mem_univ t⟩
  -- The neck centred at the height `R`, cut off below the heights at which it lies on the end.
  set v₁ := (Ioi S₁ ×ˢ univ).indicator (v₀ ∘ positiveEndChart q)
  have hin {s : ℝ} (hs : S₁ < s) (f : ℝ × ℝ → V) (t : ℝ) :
      (Ioi S₁ ×ˢ univ).indicator f (s, t) = f (s, t) :=
    indicator_of_mem (mk_mem_prod hs (mem_univ t)) f
  have hout {s : ℝ} (hs : ¬S₁ < s) (f : ℝ × ℝ → V) (t : ℝ) :
      (Ioi S₁ ×ˢ univ).indicator f (s, t) = 0 :=
    indicator_of_notMem (fun h ↦ hs (mem_prod.1 h).1) f
  have hsR (n : ℕ) (s t : ℝ) : (s - R n, t) + (R n, 0) = (s, t) := by simp
  have hwv₁ (s : ℝ) : ∀ᶠ n in atTop, ∀ t, u n (positiveEndChart q ((s, t) + (2 * R n, 0))) =
      (Ioi S₁ ×ˢ univ).indicator (u n ∘ positiveEndChart q) ((s + R n, t) + (R n, 0)) := by
    filter_upwards [hR.eventually_gt_atTop ((S₁ - s) / 2)] with n hn t
    simp only [Prod.mk_add_mk, add_zero]
    rw [hin (by linarith), comp_apply, add_assoc, ← two_mul]
  refine IsFloerNeck.reflTransGen_isActionIncreasingConnection_of_tendsto hHm
    (hcyl.periodic_hamiltonian_neg hDper) hJm (hcyl.periodic_almostComplex_neg hJcper) hB
    (hcyl.tames_almostComplex_neg hJct) hL hnd
    (isFloerNeck_indicator_comp_positiveEndChart hcyl hneck hS₁T hS₁S) hR y z (u := v₁)
    (v := v) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) ?_ ?_ (hvz.tendsto_at 0)
    (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hD hJc (fun _ _ ↦ rfl)
      hDper hB hJct hHm hv (periodicOrbitsIn.hasDerivAt z) hvz)
  · by_cases hs : S₁ < s
    · simpa only [hsR, v₁, hin hs] using (hlim₀ (h0S₁.trans_lt hs)).1
    · simp only [hsR, v₁, hout hs, tendsto_const_nhds]
  · by_cases hs : S₁ < s
    · simpa only [hsR, v₁, hin hs] using (hlim₀ (h0S₁.trans_lt hs)).2
    · simp only [hsR, v₁, hout hs, tendsto_const_nhds]
  · exact (hlim s).1.congr' ((hwv₁ s).mono fun n hn ↦ hn 0)
  · exact (hlim s).2.congr' ((hwv₁ s).mono fun n hn ↦ by simp only [hn])
  · exact (hvy.tendsto_at 0).congr' ((eventually_gt_atTop S₁).mono fun s hs ↦ by
      simp only [v₁, hin hs])
  · exact hAvy.congr' ((eventually_gt_atTop S₁).mono fun s hs ↦ by simp only [v₁, hin hs])

end Cylinder

end Chain

section Breaking

variable
  (hKG : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
    K w x = G r (r.endCoord w).im x • r.endAngularForm w) (hG : ∀ r, Periodic (G r) 1)
  (hJe : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ)) (hB : IsCompact B)
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) {LG : Puncture → ℝ≥0}
  (hLG : ∀ r, LipschitzWith (LG r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian G r)))
  (hndG : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian G r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian G r) (hLG r) 0 1) (y 0))

include hKG hG hJe hKs hKt hJ hB hJt hndG in
/-- A smooth finite-energy solution in `B` on the pair of pants converges at every end to a
one-periodic orbit, if these orbits are nondegenerate. -/
private theorem exists_mem_floerPairsOfPantsWithEnds {v : ℝ × ℝ → V}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v thricePuncturedSphereReal)
    (hvB : MapsTo v thricePuncturedSphereReal B)
    (hvF : ∀ z ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (v z)) (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z : ℝ × ℝ →ₗ[ℝ] V))
    (hvE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y : ∀ r, ω.periodicOrbitsIn (G r) B,
      v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart y := by
  have h (r : Puncture) : ∃ y : ω.periodicOrbitsIn (positiveEndHamiltonian G r) B,
      TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y.val atTop ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian G r)
        (fun t ↦ (v ∘ positiveEndChart r) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian G r) y.val)) := by
    obtain ⟨⟨y, hyp, hy, hyB, hvy, hAvy⟩, -⟩ :=
      exists_tendstoUniformly_comp_positiveEndChart_and_norm_fderiv_le (W := univ) (hKG r) (hG r)
        ((contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKG r) (hG r) hKs hKt).of_le (by simp))
        isOpen_univ ((contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ
          (hJe r)).of_le (by simp)).contDiffOn hB (subset_univ _)
        (forall_apply_of_forall_positiveEndChart_eq _ hJt (hJe r)) (hJe r) (hLG r) (hndG r)
        (hv.of_le (by simp)) hvB hvF hvE
    exact ⟨⟨y, mem_periodicOrbitsIn.2 ⟨hyp, hy, hyB⟩⟩, hvy, hAvy⟩
  choose y hvy hAvy using h
  refine ⟨fun r ↦ (positiveEndOrbitEquiv r).symm (y r), mem_floerPairsOfPantsWithEnds.2
    ⟨hv.of_le (by simp), hvB, hvF, hvE, fun r ↦ ⟨?_, ?_⟩⟩⟩
  · simpa only [coe_positiveEndOrbitEquiv_symm_apply, endSign_mul_endSign_mul] using hAvy r
  · simpa only [coe_positiveEndOrbitEquiv_symm_apply, endSign_mul_endSign_mul] using hvy r

/-- A pair of pants with prescribed ends converges, with its actions, to the orbits of the positive
end Hamiltonians which correspond to its ends. -/
private theorem tendstoUniformly_positiveEndOrbitEquiv_of_mem_floerPairsOfPantsWithEnds
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {y : ∀ r, ω.periodicOrbitsIn (G r) B} {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart y) (r : Puncture) :
    TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t))
        (positiveEndOrbitEquiv r (y r)).val atTop ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian G r)
        (fun t ↦ (v ∘ positiveEndChart r) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian G r)
          (positiveEndOrbitEquiv r (y r)).val)) := by
  have h : (positiveEndOrbitEquiv r (y r)).val = fun t ↦ (y r).val (r.endSign * t) :=
    coe_positiveEndOrbitEquiv_apply ..
  obtain ⟨-, -, -, -, hv⟩ := mem_floerPairsOfPantsWithEnds.1 hv
  exact h ▸ (hv r).symm

variable (hGH : ∀ r ≠ q, H r = G r) (hD : ContDiff ℝ (⊤ : ℕ∞) (uncurry D))
  (hJc : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (Jc p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hDper : ∀ s t, D (s, t + 1) = D (s, t)) (hJcper : ∀ s t, Jc (s, t + 1) = Jc (s, t))
  (hcyl : IsCylindricalNearEnds Jc (fun _ _ ↦ 0) D (Je q) Jp (positiveEndHamiltonian G q)
    (positiveEndHamiltonian H q) S w₀)
  (hJct : ∀ z, ∀ x ∈ B, ω.Tames (Jc z x)) {LH : ℝ≥0}
  (hLH : LipschitzWith LH (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
  (hndH : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) hLH 0 1) (y 0))

include hKG hG hJe hKs hKt hJ hB hJt hndG hGH hD hJc hDper hJcper hcyl hJct hndH

omit hKG hG hJe hKs hKt hJ hJt hGH in
/-- A Floer cylinder for the homotopy in `B` has one-periodic orbits as its ends, if these orbits
are nondegenerate. -/
private theorem exists_mem_connectingCylinderSet {E : ℝ} {w : ℝ × ℝ → V}
    (hw : w ∈ ω.floerCylinderSet Jc (fun _ _ ↦ 0) D B E) :
    ∃ (z : ω.periodicOrbitsIn (positiveEndHamiltonian G q) B)
      (z' : ω.periodicOrbitsIn (positiveEndHamiltonian H q) B),
      w ∈ ω.connectingCylinderSet Jc (fun _ _ ↦ 0) D B z z' := by
  obtain ⟨z, hzp, hz, hzB, hwz⟩ := exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
    hcyl contDiff_const hD hJc (fun _ _ ↦ rfl) hDper hJcper hB hJct (hLG q) (hndG q) hw
  obtain ⟨z', hzp', hz', hzB', hwz'⟩ :=
    exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
      hcyl contDiff_const hD hJc (fun _ _ ↦ rfl) hDper hJcper hB hJct hLH hndH hw
  exact ⟨⟨z, mem_periodicOrbitsIn.2 ⟨hzp, hz, hzB⟩⟩, ⟨z', mem_periodicOrbitsIn.2 ⟨hzp', hz', hzB'⟩⟩,
    mem_connectingCylinderSet.2 ⟨⟨E, hw⟩, hwz, hwz'⟩⟩

omit hLG hndG hLH hndH in
/-- The pairs of pants whose necks are longer than the data require have bounded energy. -/
private theorem exists_forall_mem_floerPairsOfPants_endConcat
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPantsWithEnds (endConcatPerturbation q K D (R n))
      (endConcat q J Jc (R n)) positiveEndChart x) :
    ∃ (E : ℝ) (N : ℕ), ∀ n, max T₀ 0 < R (n + N) ∧ |S| < R (n + N) ∧
      u (n + N) ∈ ω.floerPairsOfPants (endConcatPerturbation q K D (R (n + N)))
        (endConcat q J Jc (R (n + N))) H B E fun r ↦ ω.hamiltonianAction
          (positiveEndHamiltonian H r) fun t ↦ (x r).val (r.endSign * t) := by
  obtain ⟨E, hE⟩ := exists_forall_floerPairsOfPants_endConcat_subset (ω := ω) hKG hG hGH (hJe q)
    (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) (hD.of_le (by simp))
    (hJc.of_le (by simp)) hDper hJcper hcyl hB hJt hJct fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦ (x r).val (r.endSign * t)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually_gt_atTop (max (max T₀ 0) |S|))
  refine ⟨E, N, fun n ↦ ?_⟩
  obtain ⟨hT, hS⟩ := max_lt_iff.1 (hN _ (Nat.le_add_left N n))
  exact ⟨hT, hS, (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 (hu _)).1.elim
    fun E' h ↦ hE _ hT hS E' h⟩

/-- **Breaking of pairs of pants with a long continuation cylinder at an end.** Let `(K, J)` be
smooth Floer data on `S = ℂ ∖ {0, 1}` which beyond the height `T₀` of each end `r` are
`(G_r(t) dt, J_r)`, for a one-periodic `G_r`. Let `(D, Jc)` be a smooth homotopy on the cylinder,
one-periodic in `t` and stationary for `|s| ≥ S`, from the datum of the end `q` to `(H_q, J⁺)`,
read in the positive end chart. For `r ≠ q` let `H_r = G_r`. Let the almost complex structures be
tamed by `ω` on the compact set `B`, and let the one-periodic orbits in `B` of the `G_r` and of
`H_q` be nondegenerate.

Let `R_n → ∞`, and let `u_n` be Floer pairs of pants in `B` for the concatenation of these data at
`q` with the homotopy centred at the height `2R_n`, all with the ends `x_r`. Then there are
* a subsequence of the `u_n` converging on `S`, locally uniformly with first derivatives, to a Floer
  pair of pants `v` for `(K, J)`, with ends `y_r`, along which also
* the `u_n`, read in the positive end chart of `q` translated by `2R_n`, converge on the cylinder,
  locally uniformly with first derivatives, to a solution `w` of the continuation equation of
  `(D, Jc)`, with ends `z` and `z'`, and
* finite chains of connecting trajectories in `B`, along each of which the action increases
  strictly: from `y_r` to `x_r` for the end data `(G_r, J_r)`, for each `r ≠ q`; from `y_q` to `z`
  for `(G_q, J_q)`, on the neck; and from `z'` to `x_q` for `(H_q, J⁺)`, beyond the cylinder.

A chain may be empty, and then its two ends are equal. -/
theorem exists_subseq_tendsto_of_mem_floerPairsOfPantsWithEnds_endConcat
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPairsOfPantsWithEnds (endConcatPerturbation q K D (R n))
      (endConcat q J Jc (R n)) positiveEndChart x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y : ∀ r, ω.periodicOrbitsIn (G r) B)
      (z : ω.periodicOrbitsIn (positiveEndHamiltonian G q) B)
      (z' : ω.periodicOrbitsIn (positiveEndHamiltonian H q) B),
      ∃ v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart y,
      ∃ w ∈ ω.connectingCylinderSet Jc (fun _ _ ↦ 0) D B z z',
        (TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop thricePuncturedSphereReal ∧
          TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
            thricePuncturedSphereReal ∧
          TendstoLocallyUniformly (fun n ζ ↦ u (φ n) (positiveEndChart q (ζ + (2 * R (φ n), 0))))
            w atTop ∧
          TendstoLocallyUniformly (fun n ↦ fderiv ℝ fun ζ ↦
            u (φ n) (positiveEndChart q (ζ + (2 * R (φ n), 0)))) (fderiv ℝ w) atTop) ∧
        (∀ r ≠ q, Relation.ReflTransGen
          (ω.IsActionIncreasingConnection (positiveEndHamiltonian G r) (Je r) B)
            (positiveEndOrbitEquiv r (y r)).val (positiveEndOrbitEquiv r (x r)).val) ∧
        Relation.ReflTransGen
          (ω.IsActionIncreasingConnection (positiveEndHamiltonian G q) (Je q) B)
            (positiveEndOrbitEquiv q (y q)).val z.val ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection (positiveEndHamiltonian H q) Jp B)
          z'.val (positiveEndOrbitEquiv q (x q)).val := by
  have hDm := hcyl.hamiltonianT_eq_of_le_neg
  obtain ⟨E, N, hE⟩ := exists_forall_mem_floerPairsOfPants_endConcat hKG hG hJe hKs hKt hJ hB hJt
    hGH hD hJc hDper hJcper hcyl hJct hR hu
  choose hRT hRS huE using hE
  have hR' : Tendsto (fun n ↦ R (n + N)) atTop atTop := hR.comp (tendsto_add_atTop_nat N)
  have hS (n : ℕ) : S < R (n + N) := (abs_lt.1 (hRS n)).2
  have hus (n : ℕ) := contDiffOn_of_mem_floerPairsOfPants_endConcat (hKG q) (hJe q) hKs hKt hJ hD
    hJc hDper hJcper hcyl (hRT n) (hS n) (huE n)
  -- The limits on the pair of pants and on the cylinder.
  obtain ⟨φ, v, hφ, hv, hvB, hvF, hvE, huv, hduv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_endConcat (hKG q) (hJe q) hKs hKt hJ hcyl hB hJt hR'
      hRT huE
  obtain ⟨ψ, hψ, w, hw, huw, hduw⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_positiveEndChart_add_endConcat (hKG q) (hJe q) hKs
      hKt hD hJc hDper hJcper hcyl hB hJct (hR'.comp hφ.tendsto_atTop) (fun n ↦ hRT _)
      (fun n ↦ hS _) fun n ↦ huE (φ n)
  replace huv := huv.comp_tendsto hψ.tendsto_atTop
  replace hduv := hduv.comp_tendsto hψ.tendsto_atTop
  obtain ⟨y, hvy⟩ := exists_mem_floerPairsOfPantsWithEnds hKG hG hJe hKs hKt hJ hB hJt hLG hndG hv
    hvB hvF (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvE)
  have hy (r : Puncture) :=
    tendstoUniformly_positiveEndOrbitEquiv_of_mem_floerPairsOfPantsWithEnds hvy r
  have hux (n : ℕ) (r : Puncture) :=
    (tendstoUniformly_positiveEndOrbitEquiv_of_mem_floerPairsOfPantsWithEnds (hu (n + N)) r).1
  have hR'' := hR'.comp (hφ.comp hψ).tendsto_atTop
  have hneck (n : ℕ) {T : Set ℝ} := isFloerNeck_comp_positiveEndChart_add_of_endConcat (T := T)
    (hKG q) (hJe q) hKs hKt hJ hD hJc hDper hJcper hcyl (hRT n) (hS n) (huE n)
  obtain ⟨z, z', hzz'⟩ := exists_mem_connectingCylinderSet hB hLG hndG hD hJc hDper hJcper hcyl hJct
    hLH hndH hw
  obtain ⟨-, hwz, hwz'⟩ := mem_connectingCylinderSet.1 hzz'
  refine ⟨fun n ↦ φ (ψ n) + N, fun m n hmn ↦ Nat.add_lt_add_right (hφ (hψ hmn)) N, y, z, z', v,
    hvy, w, hzz', ⟨huv, hduv, huw, hduw⟩, fun r hr ↦ ?_, ?_, ?_⟩
  · exact reflTransGen_of_ne hr (hKG r) (hG r) (hGH r hr) (hJe r) hKs hKt hJ hB hJt
      (hLG r) (hndG r) (fun n ↦ (le_max_right _ _).trans_lt (hRT _))
      (fun n ↦ contDiffOn_uncurry_endConcatPerturbation hKs hD hDper (hKG q) hDm
        ((le_max_left _ _).trans_lt (hRT _)) (hS _))
      (fun n ↦ contDiffOn_uncurry_endConcatPerturbation hKt hD hDper (hKG q) hDm
        ((le_max_left _ _).trans_lt (hRT _)) (hS _))
      (fun n ↦ contDiffOn_toContinuousLinearMap_endConcat hJ hJc hJcper (hJe q)
        hcyl.almostComplex_eq_of_le_neg (hRT _) (hS _))
      (fun n ↦ huE (φ (ψ n))) (fun n ↦ hux _ r)
      (mem_floerPairsOfPantsWithEnds_positiveEndChart.1 hvy).1.choose_spec huv hduv (hy r).1
  · exact reflTransGen_neck hD hJc hDper hJcper hcyl hB hJct hR'' (fun n ↦ hRT _)
      (fun n ↦ hneck (φ (ψ n))) (fun n ↦ (hus _).of_le (by simp)) hw huw hduw (hLG q)
      (hndG q) (hv.of_le (by simp)) huv hduv (hy q).1 (hy q).2 hwz
  · exact reflTransGen_atTop hD hJc hDper hJcper hcyl hB hJct hR'' (fun n ↦ hRT _)
      (fun n ↦ hRS _) (fun n ↦ hneck (φ (ψ n))) (fun n ↦ (hus _).of_le (by simp)) hw huw hduw
      hLH hndH (fun n ↦ hux _ q) hwz'

end Breaking

end TauCeti.SymplecticForm
