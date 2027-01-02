/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity

/-!
# Continuation cylinders from Sobolev perturbations

Let `(V, ω)` be a symplectic vector space, let `H_{(s, t)}` be a homotopy from the Hamiltonian `H₋`
to `H₊` and `J_{(s, t)}` a family of almost complex structures, cylindrical near the ends, and let
`w` be a continuation cylinder from an orbit `x₋` of `H₋` to an orbit `x₊` of `H₊`, with values in a
compact set `B` on which `ω` tames `J`. For `2 < q < ∞` and `ξ ∈ W^{1,q}(ℝ × S¹, V)` such that
`w + ξ` takes values in `B`, this file shows that `w + ξ` is a continuation cylinder from `x₋` to
`x₊` exactly when it solves the Floer equation almost everywhere
(`TauCeti.SymplecticForm.add_continuousValue_mem_connectingCylinderSet_iff_ae_floer`). Continuation
cylinders near `w` are therefore the zeros of a section on a Banach space. The same holds around any
smooth map `w` with these ends and with `∂_s w` bounded, such as a pre-glued map
(`TauCeti.SymplecticForm.`
`add_continuousValue_mem_connectingCylinderSet_iff_ae_floer_of_tendstoUniformly`).

A weak solution is smooth by elliptic regularity, and its loops converge to the orbits since `ξ`
decays at the ends. What remains is that its energy is finite. As `q ≠ 2`, this does not follow from
integrability of `∂_s ξ` alone. On the two ends the map solves the equation of the data `(H₋, J₋)`
and `(H₊, J₊)`, where the local energy is bounded by the `L^q` norm of `∂_s ξ`, so its derivative is
bounded there (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_memLp_fderiv_sub`). On the
compact middle part the derivative is bounded by continuity. Hence the actions of the loops converge
at both ends, and the energy identity of continuation cylinders expresses the energy by their limits
and by the integral of `∂_s H` along the map, which is supported in the middle part
(`TauCeti.SymplecticForm.mem_connectingCylinderSet_of_memLp_fderiv_sub`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on finite energy and on continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 4, on derivative bounds from energy bounds.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open Floer
open CylinderSobolev (continuousValue continuousValue_add_one ae_eq_jet_continuousValue)
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ u : ℝ × ℝ → V} {q : ℝ≥0∞}

section

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ 2 (uncurry H))
  (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hH hJ hJper hB hJt

/-- Let `H` and `J` be of class `C²` and cylindrical near the ends, with `J` of period one in `t`. A
smooth solution `u` of the Floer equation of these data, of period one in `t` and with values in a
compact set on which `ω` tames `J`, has bounded derivative if `∂_s u` differs by an element of `L^q`
from a map that is bounded and of period one in `t` almost everywhere. -/
private theorem exists_forall_norm_fderiv_le_of_isCylindricalNearEnds (hq : 2 ≤ q)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huper : ∀ s t, u (s, t + 1) = u (s, t)) (huB : ∀ z, u z ∈ B)
    (hufl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) H u z : ℝ × ℝ →ₗ[ℝ] V))
    {g : ℝ × ℝ → V} (hgper : ∀ᵐ z : ℝ × ℝ, g (z.1, z.2 + 1) = g z) {M : ℝ}
    (hgM : ∀ᵐ z, ‖g z‖ ≤ M) (hug : MemLp (fun z ↦ fderiv ℝ u z (1, 0) - g z) q stripMeasure) :
    ∃ C, ∀ z, ‖fderiv ℝ u z‖ ≤ C := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJ hH
  obtain ⟨Cm, hCm⟩ := exists_forall_norm_fderiv_le_of_memLp_fderiv_sub hq
    hHm hJm (hcyl.periodic_almostComplex_neg hJper) hB
    (hcyl.tames_almostComplex_neg hJt) (A := Iio (-R)) isOpen_Iio hu.contDiffOn
    (fun s _ ↦ huper s) (fun z _ ↦ huB z)
    (fun z hz ↦
      (hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le_neg u (le_of_lt hz.1)).2 (hufl z))
    (ae_restrict_of_ae hgper) (ae_restrict_of_ae hgM) (hug.restrict _)
  obtain ⟨Cp, hCp⟩ := exists_forall_norm_fderiv_le_of_memLp_fderiv_sub hq
    hHp hJp (hcyl.periodic_almostComplex_pos hJper) hB
    (hcyl.tames_almostComplex_pos hJt) (A := Ioi R) isOpen_Ioi hu.contDiffOn
    (fun s _ ↦ huper s) (fun z _ ↦ huB z)
    (fun z hz ↦ (hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le u (le_of_lt hz.1)).2 (hufl z))
    (ae_restrict_of_ae hgper) (ae_restrict_of_ae hgM) (hug.restrict _)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hu.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C (max Cm Cp), fun ⟨s, t⟩ ↦ ?_⟩
  rcases lt_or_ge s (-(R + 1)) with hs | hs
  · exact (hCm s t fun σ hσ ↦ by simp only [mem_Iio]; linarith [hσ.2]).trans (by simp)
  rcases lt_or_ge (R + 1) s with hs' | hs'
  · exact (hCp s t fun σ hσ ↦ by simp only [mem_Ioi]; linarith [hσ.1]).trans (by simp)
  · -- Reduce to `t ∈ [0, 1)` by periodicity.
    have hper : Periodic (fun t ↦ fderiv ℝ u (s, t)) 1 :=
      fun t ↦ fderiv_add_snd_of_periodic_snd huper s t
    obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ one_pos t
    exact heq ▸ (hC (s, t') ⟨⟨hs, hs'⟩, Ico_subset_Icc_self ht'⟩).trans (le_max_left _ _)

variable {xm xp : ℝ → V}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hxm hxp

/-- **Solutions at finite `W^{1,q}` distance from a map with bounded `s`-derivative are continuation
cylinders.** Let `H` and `J` be of class `C²` and cylindrical near the ends, with Hamiltonians `H₋`
and `H₊` there, and let `J` have period one in `t`. Let `u` be a smooth solution of the Floer
equation of the homotopy `H` and of `J`, of period one in `t` and with values in a compact set `B`
on which `ω` tames `J`, whose loops `u(s, ·)` converge uniformly to the orbit `x₋` of `H₋` as
`s → -∞` and to the orbit `x₊` of `H₊` as `s → ∞`. Let `g` be bounded and of period one in `t`
almost everywhere, not assumed measurable, such that `∂_s u - g` lies in `L^q` on the strip for some
`2 ≤ q ≤ ∞`. Then `u` is a Floer cylinder from `x₋` to `x₊`; that is, it has finite energy. -/
theorem mem_connectingCylinderSet_of_memLp_fderiv_sub (hq : 2 ≤ q)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huper : ∀ s t, u (s, t + 1) = u (s, t)) (huB : ∀ z, u z ∈ B)
    (hufl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) H u z : ℝ × ℝ →ₗ[ℝ] V))
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    {g : ℝ × ℝ → V} (hgper : ∀ᵐ z : ℝ × ℝ, g (z.1, z.2 + 1) = g z) {M : ℝ}
    (hgM : ∀ᵐ z, ‖g z‖ ≤ M) (hug : MemLp (fun z ↦ fderiv ℝ u z (1, 0) - g z) q stripMeasure) :
    u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp := by
  obtain ⟨C, hC⟩ := exists_forall_norm_fderiv_le_of_isCylindricalNearEnds hcyl hH hJ hJper hB hJt
    hq hu huper huB hufl hgper hgM hug
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hu0 (s : ℝ) : u (s, 1) = u (s, 0) := by simpa using huper s 0
  -- The actions of the loops converge at an end, where the homotopy is constant.
  have hA {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {x : ℝ → V}
      (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t) {l : Filter ℝ} [l.NeBot]
      [l.IsCountablyGenerated] (hl : ∀ᶠ s in l, ∀ t, H (s, t) = He t)
      (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
      Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) l
        (𝓝 (ω.hamiltonianAction He x)) := by
    refine (ω.tendsto_hamiltonianAction_slice_of_tendstoUniformly hHe.continuous hu1 hu0 hC
      (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0) (hHe.of_le (by norm_num)) hx)
      (tendsto_nhds_unique ((hlim.tendsto_at 1).congr hu0) (hlim.tendsto_at 0)) hlim).congr'
        (hl.mono fun s hs ↦ ?_)
    simp only [hs]
  have hE := ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral
    (J := fun z ↦ J z (u z)) (fun z _ ↦ hJt z _ (huB z)) (hH.of_le one_le_two) isOpen_univ
    (hu.of_le (by simp)).contDiffOn (subset_univ _) hu0
    (fun z _ ↦ by simpa using (ω.isComplexLinearMap_perturbedFDeriv_iff _ _ _ u z).1 (hufl z))
    (integrableOn_univ_prod_fderiv (a := -R) (b := R)
      (contMDiff_prod_modelWithCornersSelf_iff.2 (hH.of_le one_le_two).contMDiff) hu1.contMDiff
      (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le_neg (s, t) hs)
      (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le (s, t) hs))
    (hA (hcyl.contDiff_endData_neg hJ hH).2 hxm
      ((eventually_le_atBot (-R)).mono fun s hs t ↦ hcyl.hamiltonianT_eq_of_le_neg (s, t) hs) hum)
    (hA (hcyl.contDiff_endData_pos hJ hH).2 hxp
      ((eventually_ge_atTop R).mono fun s hs t ↦ hcyl.hamiltonianT_eq_of_le (s, t) hs) hup)
  exact mem_connectingCylinderSet.2 ⟨⟨_, mem_floerCylinderSet.2 ⟨hu, huper, huB, hufl, hE.le⟩⟩,
    hum, hup⟩

end

section

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hHper : ∀ s t, H (s, t + 1) = H (s, t)) {xm xp : ℝ → V}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hcyl hH hJ hJper hB hJt hHper hxm hxp

/-- **Continuation cylinders near a map with the right ends are weak solutions.** Let `H` be a
smooth homotopy and `J` a smooth family of almost complex structures, of period one in `t` and
cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`. Let `w` be a smooth map of
period one in `t` with `∂_s w` bounded, whose loops `w(s, ·)` converge uniformly to the orbit `x₋`
of `H₋` as `s → -∞` and to the orbit `x₊` of `H₊` as `s → ∞`; it need not solve the Floer equation.
Let `ξ ∈ W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`, be such that `w + ξ` takes values in `B`. Then `w + ξ` is
a Floer cylinder from `x₋` to `x₊` exactly when it solves the Floer equation almost everywhere. -/
theorem add_continuousValue_mem_connectingCylinderSet_iff_ae_floer_of_tendstoUniformly
    [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) {w : ℝ × ℝ → V} (hws : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwper : ∀ s t, w (s, t + 1) = w (s, t)) {M : ℝ} (hwM : ∀ z, ‖fderiv ℝ w z (1, 0)‖ ≤ M)
    (hwm : TendstoUniformly (fun s t ↦ w (s, t)) xm atBot)
    (hwp : TendstoUniformly (fun s t ↦ w (s, t)) xp atTop)
    {ξ : CylinderSobolev.W1p V q} (hmem : ∀ z, w z + continuousValue q ξ z ∈ B) :
    (fun z ↦ w z + continuousValue q ξ z) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ↔
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J z (w z + continuousValue q ξ z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z) (w z + continuousValue q ξ z)) = 0 := by
  have hw1 : ContDiff ℝ 1 w := hws.of_le (by simp)
  constructor
  · intro h
    obtain ⟨⟨E', hu⟩, -, -⟩ := mem_connectingCylinderSet.1 h
    have hu1 := contDiff_of_mem_floerCylinderSet (n := 1) hu
    have hsub : (fun z ↦ w z + continuousValue q ξ z) - w = continuousValue q ξ :=
      funext fun z ↦ add_sub_cancel_left _ _
    have hξ1 : ContDiff ℝ 1 (continuousValue q ξ) := hsub ▸ hu1.sub hw1
    have h := ω.ae_floer_add_of_floerOperator_eq_zero hq hqt
      (hw1.differentiable one_ne_zero) (hu1.differentiable one_ne_zero) hwper
      (periodic_of_mem_floerCylinderSet hu)
      (fun z _ ↦ (ω.floerOperator_eq_zero_iff J (fun _ _ ↦ 0) H _ z).2
        (isComplexLinearMap_of_mem_floerCylinderSet hu z))
      (hsub ▸ ae_eq_jet_continuousValue hq hqt ξ hξ1)
    simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using h
  · intro hξ
    obtain ⟨hsm, hfl⟩ :=
      ω.contDiff_add_continuousValue_and_isComplexLinearMap_perturbedFDeriv_of_ae_floer hq hqt
        le_top hH hHper hJ hJper hws hwper hξ
    have hdecay {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :=
      CylinderSobolev.tendstoUniformly_continuousValue hq hqt ξ hl
    exact mem_connectingCylinderSet_of_memLp_fderiv_sub hcyl (hH.of_le (by simp))
      (hJ.of_le (by simp)) hJper hB hJt hxm hxp hq.le hsm
      (fun s t ↦ by simp only [hwper s t, continuousValue_add_one hq hqt]) hmem hfl
      (by simpa only [add_zero, Pi.add_def] using hwm.add (hdecay atBot_le_cocompact))
      (by simpa only [add_zero, Pi.add_def] using hwp.add (hdecay atTop_le_cocompact))
      (.of_forall fun z ↦ by rw [fderiv_add_snd_of_periodic_snd hwper z.1 z.2])
      (.of_forall hwM)
      (CylinderSobolev.memLp_fderiv_add_continuousValue_sub hq hqt hw1 (hsm.of_le (by simp)) _)

/-- **Continuation cylinders near a cylinder are weak solutions.** Let `H` be a smooth homotopy and
`J` a smooth family of almost complex structures, of period one in `t` and cylindrical near the
ends, with `J` tamed by `ω` on the compact set `B`. Let `w` be a Floer cylinder in `B` from the
orbit `x₋` of `H₋` to the orbit `x₊` of `H₊`, and let `ξ ∈ W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`, be such
that `w + ξ` takes values in `B`. Then `w + ξ` is a Floer cylinder from `x₋` to `x₊` exactly when it
solves the Floer equation almost everywhere. -/
theorem add_continuousValue_mem_connectingCylinderSet_iff_ae_floer [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞) {w : ℝ × ℝ → V} (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    {ξ : CylinderSobolev.W1p V q} (hmem : ∀ z, w z + continuousValue q ξ z ∈ B) :
    (fun z ↦ w z + continuousValue q ξ z) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ↔
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J z (w z + continuousValue q ξ z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z) (w z + continuousValue q ξ z)) = 0 := by
  obtain ⟨⟨E, hwE⟩, hwm, hwp⟩ := mem_connectingCylinderSet.1 hw
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hB hJt E
  exact add_continuousValue_mem_connectingCylinderSet_iff_ae_floer_of_tendstoUniformly hcyl hH hJ
    hJper hB hJt hHper hxm hxp hq hqt (contDiff_of_mem_floerCylinderSet hwE)
    (periodic_of_mem_floerCylinderSet hwE)
    (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (1, 0) (by simp)).trans (hM w hwE z)) hwm hwp
    hmem

end

end TauCeti.SymplecticForm
