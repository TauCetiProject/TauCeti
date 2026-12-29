/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter.Family
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The end of the moduli space of PSS planes at a broken plane

Let `(V, ω)` be a finite-dimensional symplectic vector space. Let `u` be a Floer plane for the
perturbation of the positive PSS plane given by a Hamiltonian `H`, asymptotic to a one-periodic
orbit `x`, and let `v` be a nonstationary connecting trajectory from `x` to an orbit `x₁`. Suppose
that `u` is regular and rigid, its linearized operator `D_u` being bijective, and that `v` is
regular of index one, `D_v` being onto with its kernel spanned by the infinitesimal translation.
This file proves that the broken plane `(u, v)` is the limit of exactly one end of the moduli space
`TauCeti.SymplecticForm.floerPlaneSpace` of Floer planes asymptotic to `x₁`
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_floerPlaneSpace`):

* there is a family `G_R` of Floer planes asymptotic to `x₁`, for `R > R₀`, which is an *open
  embedding* of the ray `(R₀, ∞)` into the moduli space;
* as `R → ∞` the planes `G_R` converge to `u`, and their ends, translated by `2R`, to `v`, while the
  `G_R` leave every compact set of the moduli space;
* every Floer plane asymptotic to `x₁` near the broken one is one of the `G_R`.

The one-dimensional moduli spaces of planes are used to show that the chain counting rigid PSS
planes, the unit of Floer homology, is a cycle: the coefficient of `x₁` in its boundary counts the
broken planes `(u, v)` through all intermediate orbits `x`, and by the theorem each of them is one
end of the space of planes asymptotic to `x₁`. That there are no other ends is a matter of
compactness, and is not proved here.

The planes `G_R = w_R + ξ_R` are those of
`TauCeti.SymplecticForm.exists_continuousOn_endConstraint_eq_zero_ae_floerConformal`. Their
asymptotic orbit is `x₁` because nondegenerate orbits are isolated. They are different for different
`R`: far out on the end, a common plane for two parameters would be close in `C¹` to `v`, and the
end constraint would make it cross a hyperplane transverse to `v` twice. That they exhaust a
neighbourhood of the broken plane is
`TauCeti.Floer.PSSPlane.exists_tendsto_eventually_eq_preglueEnd_add_continuousValue`. The Floer
equation on the plane is not invariant under translations along the end, so unlike for broken
trajectories (`TauCeti.Geometry.Symplectic.Floer.Gluing.End`) no quotient is taken.

The planes are considered in a compact neighbourhood `B` of a compact set `B₀` containing `u` and
`v`, since the glued planes lie near `u` and `v`, not necessarily in `B₀`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  spaces of trajectories, their compactification and the gluing theorem.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace Floer.PSSPlane

/-- **The end lift as a continuous map**: the map `(s, t) ↦ exp (2π ε (s + i t))` in the real
coordinates `ℝ × ℝ ≃ ℂ`, where `ε` is the sign of the end. Precomposition with it reads a continuous
map of the plane on the cylindrical end. -/
noncomputable def realEndLift (p : PSSPlane) : C(ℝ × ℝ, ℝ × ℝ) where
  toFun := realChart p.cylindricalEndLift
  continuous_toFun := (contDiff_realChart (n := 0) p.contDiff_cylindricalEndLift).continuous

@[simp]
theorem coe_realEndLift (p : PSSPlane) : ⇑p.realEndLift = realChart p.cylindricalEndLift :=
  (rfl)

end Floer.PSSPlane

namespace SymplecticForm

open Floer Floer.PSSPlane

/-- **An end of a space from a family that exhausts a neighbourhood of a limit point.** Let `M` be a
subset of a Hausdorff space `X`, and `G` a continuous injective family in `M`, for `R > a`, that
converges to a point `u ∉ M` as `R → ∞`, while its images under maps `T_R : X → Y` converge to
`v`. Suppose that every `w ∈ M` near `u`, for which `T_R w` is near `v` for some large `R`, is
`G_{R'}` with `|R' - R| ≤ 1`. Then `G` is an open embedding of a shorter ray and leaves every
compact subset of `M`. -/
private theorem exists_isOpenEmbedding_of_injective {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {M : Set X} {u : X} (hu : u ∉ M) {v : Y} {T : ℝ → X → Y}
    (hT : ∀ R, Continuous (T R)) {a : ℝ} {G : Ioi a → M} (hG : Continuous G) (hinj : Injective G)
    (hGu : Tendsto (fun R ↦ (G R).val) atTop (𝓝 u))
    (hGv : Tendsto (fun R : Ioi a ↦ T R (G R).val) atTop (𝓝 v))
    (hnear : ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ, ∀ w : M, ∀ R ≥ ρ, w.val ∈ U → T R w.val ∈ W →
      ∃ R' : ℝ, |R' - R| ≤ 1 ∧ ∀ h : a < R', G ⟨R', h⟩ = w) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → M), IsOpenEmbedding G ∧
      Tendsto (fun R ↦ (G R).val) atTop (𝓝 u) ∧
      Tendsto (fun R : Ioi R₀ ↦ T R (G R).val) atTop (𝓝 v) ∧
      Tendsto G atTop (cocompact _) ∧
      ∀ r : ℝ, ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ, ∀ w : M, ∀ R ≥ ρ, w.val ∈ U → T R w.val ∈ W →
        ∃ R' : Ioi R₀, r < R' ∧ G R' = w := by
  obtain ⟨U, hU, W, hW, ρ, hρ⟩ := hnear
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((hGu.eventually (eventually_mem_nhds_iff.2 hU)).and
    (hGv.eventually (eventually_mem_nhds_iff.2 hW)))
  have hnear' (w : M) {R : ℝ} (hRρ : ρ ≤ R) (hR : a + 1 < R) (hwU : w.val ∈ U)
      (hwW : T R w.val ∈ W) : ∃ R' : Ioi a, (R' : ℝ) ∈ Icc (R - 1) (R + 1) ∧ G R' = w := by
    obtain ⟨R', hR', h⟩ := hρ w R hRρ hwU hwW
    obtain ⟨h₁, h₂⟩ := abs_le.1 hR'
    exact ⟨⟨R', show a < R' by linarith⟩, ⟨by linarith, by linarith⟩, h _⟩
  let b := max (a + 1) (max ρ (R₁ : ℝ))
  obtain ⟨hab, hρb, hR₁b⟩ : a + 1 ≤ b ∧ ρ ≤ b ∧ (R₁ : ℝ) ≤ b := by simp [b]
  let i : Ioi b → Ioi a := fun R ↦ ⟨R, (show a < b by linarith).trans R.property⟩
  have hi : IsOpenEmbedding i := .of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  have hib : Tendsto i atTop atTop := tendsto_Ioi_atTop.2 (tendsto_comp_val_Ioi_atTop.2 tendsto_id)
  -- A compact subset of `M` is closed in `X` and does not contain `u`.
  have hco : Tendsto G atTop (cocompact _) := hasBasis_cocompact.tendsto_right_iff.2 fun C hC ↦
    (hGu.eventually ((hC.image continuous_subtypeVal).isClosed.isOpen_compl.mem_nhds
      (show u ∉ Subtype.val '' C by rintro ⟨w, -, rfl⟩; exact hu w.property))).mono
        fun R hR hRC ↦ hR (mem_image_of_mem _ hRC)
  refine ⟨b, G ∘ i, hG.isOpenEmbedding_comp_of_isCompact_image_mem_nhds hinj hi
      (fun R ↦ ⟨Subtype.val ⁻¹' Icc (R - 1) (R + 1), ?_, ?_⟩), hGu.comp hib, hGv.comp hib,
    hco.comp hib, fun r ↦ ⟨U, hU, W, hW, max b r + 2, fun w R hR hwU hwW ↦ ?_⟩⟩
  · refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 isCompact_Icc
    rw [Subtype.range_coe]
    exact fun r hr ↦ show a < r by linarith [hr.1, mem_Ioi.1 R.property]
  · obtain ⟨hRU, hRW⟩ := hR₁ (i R) (hR₁b.trans R.property.le)
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hRU,
      ((hT R).comp continuous_subtypeVal).continuousAt.preimage_mem_nhds hRW] with w hwU hwW
    exact hnear' w (hρb.trans R.property.le) (hab.trans_lt R.property) hwU hwW
  · obtain ⟨hb, hr⟩ := max_le_iff.1 (le_sub_iff_add_le.2 hR)
    obtain ⟨R', hR', h⟩ := hnear' w (by linarith) (by linarith) hwU hwW
    exact ⟨⟨R', show b < R' by linarith [hR'.1]⟩, show r < R' by linarith [hR'.1], h⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {T₀ : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {B : Set V} {L : ℝ≥0} {x x₁ : ℝ → V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ V] in
/-- The glued planes `w_R + ξ_R` depend continuously on the gluing parameter and the point together,
if `ξ_R ∈ W^{1,p}(ℂ)` depends continuously on `R`. -/
private theorem continuous_preglueEnd_add_continuousValue [CompleteSpace V] {u v : ℝ × ℝ → V}
    {a : ℝ} (ha : 1 ≤ a) (hx : Continuous x) (hxper : Periodic x 1) (hu : Continuous u)
    (hv : Continuous v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {ξ : ℝ → W1p V univ cylindricalWeight p} (hξ : ContinuousOn ξ (Ioi a)) :
    Continuous fun q : Ioi a × (ℝ × ℝ) ↦ preglueEnd x u v q.1 q.2 +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ q.1) q.2 := by
  have hξ' : Continuous fun R : Ioi a ↦
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) :=
    (continuousValue p hasBoundedGeometry_cylindricalWeight).continuous.comp
      (continuousOn_iff_continuous_domRestrict.1 hξ)
  exact ((contDiffOn_uncurry_preglueEnd (n := 0) (contDiff_zero.2 hx) hxper (contDiff_zero.2 hu)
    (contDiff_zero.2 hv) hvper).continuousOn.comp_continuous
      (continuous_subtypeVal.fst'.prodMk continuous_snd) fun q ↦
        ⟨ha.trans_lt q.1.property, mem_univ _⟩).add ((hξ'.comp continuous_fst).eval continuous_snd)

/-- **Equal glued planes have close parameters.** Let `ξ_R → 0` in `W^{1,p}(ℂ)`, and let `v` be a
connecting trajectory with different ends. If `w_R + ξ_R = w_{R'} + ξ_{R'}` along pairs `(R, R')`
with `R' ≤ R` and `R' → ∞`, then `2 (R - R') → 0`: far out on the end the common map is close both
to `v` translated by `2R` and to `v` translated by `2R'`. -/
private theorem tendsto_zero_of_preglueEnd_add_continuousValue_eq {u v : ℝ × ℝ → V}
    (hx : Periodic x 1) (hv : ω.IsConnectingTrajectory H Je B x x₁ v) (hne : x ≠ x₁)
    {ξ : ℝ → W1p V univ cylindricalWeight p} (hξ : Tendsto ξ atTop (𝓝 0)) {l : Filter (ℝ × ℝ)}
    (h₁ : Tendsto Prod.fst l atTop) (h₂ : Tendsto Prod.snd l atTop)
    (hl : ∀ᶠ q in l, q.2 ≤ q.1 ∧ ∀ z, preglueEnd x u v q.1 z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ q.1) z =
      preglueEnd x u v q.2 z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ q.2) z) :
    Tendsto (fun q : ℝ × ℝ ↦ 2 * (q.1 - q.2)) l (𝓝 0) := by
  refine hv.tendsto_zero_of_tendsto_comp_add hne fun z ↦ ?_
  have hgv := (tendstoLocallyUniformly_preglueEnd_add_continuousValue_realChart (u := u) hx
    hv.periodic hξ).tendsto_at z
  set T := continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight
  have hTξ : Tendsto (fun q : ℝ × ℝ ↦ T (ξ q.2)) l (𝓝 0) :=
    (T.continuous.tendsto' _ _ (map_zero _)).comp (hξ.comp h₂)
  have hT : Tendsto (fun q : ℝ × ℝ ↦
      T (ξ q.2) (realChart positive.cylindricalEndLift (z + (2 * q.1, 0)))) l (𝓝 0) :=
    squeeze_zero_norm (fun q ↦ (T (ξ q.2)).norm_coe_le_norm _) (by simpa using hTξ.norm)
  have h := (hgv.comp h₁).sub hT
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hl, h₂.eventually_ge_atTop 0, h₂.eventually_ge_atTop (1 - z.1)]
    with q ⟨hq, hqg⟩ h0 hz
  have hadd : z + (2 * q.1, 0) = z + (2 * (q.1 - q.2), 0) + (2 * q.2, 0) := by
    ext <;> simp; ring
  rw [comp_apply, hqg, add_sub_cancel_right, hadd, preglueEnd_realChart_add_of_one_le hx
    hv.periodic h0 (by simp only [Prod.fst_add]; linarith)]

section Data

variable {u v : ℝ × ℝ → V} (hH : Periodic H 1) (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
  (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
  (hv : ω.IsConnectingTrajectory H Je B x x₁ v)
include hH hHs hJ hJeq hB hJt hnd hu hv

/-- **The glued maps are Floer planes asymptotic to the far end of the trajectory.** Let `ξ` be
small in `W^{1,p}(ℂ)`, and let `w_R + ξ`, for the pre-glued plane `w_R = preglueEnd x u v R`, take
values in `B` and solve the Floer equation almost everywhere. Then it is a Floer plane in `B`
asymptotic to the end `x₁` of `v`: far out on the end it is uniformly close to a translate of `v`,
and nondegenerate orbits are isolated. -/
private theorem exists_pos_forall_isFloerPlane_preglueEnd_add_continuousValue (hp : 2 < p)
    (hpt : p ≠ ∞) : ∃ ε > 0, ∀ R ≥ 1, ∀ ξ : W1p V univ cylindricalWeight p, ‖ξ‖ ≤ ε →
      (∀ z, preglueEnd x u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight ξ z ∈ B) →
      (∀ᵐ z ∂areaMeasure univ cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
          (J z (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z
            (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) →
      ω.IsFloerPlane (positive.perturbation H) J B x₁ fun z ↦ preglueEnd x u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight ξ z := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs τ
  have hKH (w : ℂ) (y : V) (_ : w ≠ 0) (hw : max T₀ 2 ≤ (positive.endCoord w).re) :
      positive.perturbation H w y = H (positive.endCoord w).im y • positive.endAngularForm w :=
    perturbation_eq_smul_endAngularForm (by simpa using (le_max_right _ _).trans hw) y
  have hJeq' (ζ : ℝ × ℝ) (hζ : max T₀ 2 ≤ ζ.1) := hJeq ζ ((le_max_left _ _).trans hζ)
  have hJet (t : ℝ) (y : V) (hy : y ∈ B) := ω.tames_endStructure_of_eq (fun z ↦ hJt z y hy) hJeq t
  have hJe := contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le)
    (hJ.of_le (hle (n := 2)))
  have hHs2 : ContDiff ℝ 2 (uncurry H) := hHs.of_le (hle (n := 2))
  obtain ⟨hx, hx₁⟩ := hv.hasDerivAt_ends hHs2 hH hJe (periodic_endStructure_of_eq hJeq) hB hJet hL
    hnd
  obtain ⟨ε, hε, hiso⟩ := ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hx₁
    (hnd x₁ hv.right_periodic hx₁ (hv.right_mem hB.isClosed))
  set T := continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight
  refine ⟨ε / 2 / (‖T‖ + 1), by positivity, fun R hR ξ hξ hmem hfl ↦ ?_⟩
  have hxc : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hHs2 hx
  -- By elliptic regularity `w_R + ξ` is a classical solution, so it is asymptotic to an orbit.
  obtain ⟨hc, hF⟩ := ω.contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
    hasBoundedGeometry_cylindricalWeight hp hpt le_top hJ.contDiffOn
    ((hK 1).of_le (by simp)).contDiffOn ((hK Complex.I).of_le (by simp)).contDiffOn
    (contDiff_preglueEnd (n := 1) (hxc.of_le one_le_two) hu.periodic hu.contDiff (hv.contDiff_nat 1)
      hv.periodic hR).contDiffOn hfl
  obtain ⟨y, hy, hwy, -⟩ := exists_isFloerPlane_and_tendsto_hamiltonianAction hKH hH hB hJt hJeq' hL
    hnd (hK 1) (hK Complex.I) hJ ((contDiffOn_univ.1 hc).of_le (by simp)) hmem
    fun z ↦ (ω.floerOperator_eq_zero_iff J _ _ _ z).1 (hF z (mem_univ z))
  -- That orbit is close to `x₁`.
  have hval (z : ℝ × ℝ) : ‖T ξ z‖ ≤ ε / 2 := by
    calc ‖T ξ z‖ ≤ ‖T‖ * ‖ξ‖ := ((T ξ).norm_coe_le_norm z).trans (T.le_opNorm ξ)
      _ ≤ (‖T‖ + 1) * (ε / 2 / (‖T‖ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hvR : Tendsto (fun s ↦ v (s - 2 * R, 0)) atTop (𝓝 (x₁ 0)) :=
    (hv.tendstoUniformly_atTop.tendsto_at 0).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hyx : dist (y 0) (x₁ 0) ≤ ε / 2 := by
    rw [dist_eq_norm]
    refine le_of_tendsto ((hwy.tendstoUniformly.tendsto_at 0).sub hvR).norm ?_
    filter_upwards [eventually_ge_atTop (R + 1)] with s hs
    rw [comp_apply, preglueEnd_realChart_of_add_one_le hu.periodic hv.periodic (by linarith) hs,
      add_sub_cancel_left]
    exact hval _
  exact hiso y hwy.periodic hy (hyx.trans_lt (half_lt_self hε)) ▸ hwy

/-- **The glued planes are different.** Let `ξ_R → 0` in `W^{1,p}(ℂ)` satisfy the end constraint of
a functional `m` at `z₀` with `m (∂s v z₀) ≠ 0`, and suppose that the maps `w_R + ξ_R` are Floer
planes asymptotic to `x₁`. If the ends of `v` are different, then `w_R + ξ_R` and `w_{R'} + ξ_{R'}`
are different for large `R ≠ R'`: a common plane, read far out on the end, would be close in `C¹`
to `v` and cross the hyperplane `m = m (v z₀)` twice near `z₀`. -/
private theorem exists_forall_eq_of_preglueEnd_add_continuousValue_eq (hne : x ≠ x₁)
    {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ} (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0)
    {ξ : ℝ → W1p V univ cylindricalWeight p} (hξ : Tendsto ξ atTop (𝓝 0))
    (hξm : ∀ᶠ R in atTop, endConstraint p z₀ m R (ξ R) = 0)
    (hG : ∀ᶠ R in atTop, ω.IsFloerPlane (positive.perturbation H) J B x₁ fun z ↦
      preglueEnd x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) :
    ∃ R₀ : ℝ, ∀ R > R₀, ∀ R' > R₀,
      (∀ z, preglueEnd x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z =
        preglueEnd x u v R' z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R') z) → R = R' := by
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs τ
  have hKH (w : ℂ) (y : V) (_ : w ≠ 0) (hw : max T₀ 2 ≤ (positive.endCoord w).re) :
      positive.perturbation H w y = H (positive.endCoord w).im y • positive.endAngularForm w :=
    perturbation_eq_smul_endAngularForm (by simpa using (le_max_right _ _).trans hw) y
  have hJeq' (ζ : ℝ × ℝ) (hζ : max T₀ 2 ≤ ζ.1) := hJeq ζ ((le_max_left _ _).trans hζ)
  set T := continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight
  set g : ℝ → ℝ × ℝ → V := fun R z ↦ preglueEnd x u v R z + T (ξ R) z
  set φ := realChart positive.cylindricalEndLift
  -- Pairs of parameters of the same glued plane.
  let l : Filter (ℝ × ℝ) := (atTop ×ˢ atTop) ⊓ 𝓟 {q | q.2 ≤ q.1 ∧ ∀ z, g q.1 z = g q.2 z}
  have h₁ : Tendsto Prod.fst l atTop := tendsto_fst.mono_left inf_le_left
  have h₂ : Tendsto Prod.snd l atTop := tendsto_snd.mono_left inf_le_left
  have hl : ∀ᶠ q in l, q.2 ≤ q.1 ∧ ∀ z, g q.1 z = g q.2 z := mem_inf_of_right (mem_principal_self _)
  have hgv (z : ℝ × ℝ) : Tendsto (fun R ↦ g R (φ (z + (2 * R, 0)))) atTop (𝓝 (v z)) :=
    (tendstoLocallyUniformly_preglueEnd_add_continuousValue_realChart (u := u) hu.periodic
      hv.periodic hξ).tendsto_at z
  have hadd (z : ℝ × ℝ) (q : ℝ × ℝ) :
      z + (2 * (q.1 - q.2), 0) + (2 * q.2, 0) = z + (2 * q.1, 0) := by ext <;> simp; ring
  have ha : Tendsto (fun q : ℝ × ℝ ↦ 2 * (q.1 - q.2)) l (𝓝 0) :=
    tendsto_zero_of_preglueEnd_add_continuousValue_eq hu.periodic hv hne hξ h₁ h₂ hl
  have hd := IsFloerPlane.tendstoLocallyUniformly_fderiv_comp_realChart_add hKH hH hB hJt hJeq'
    (hK 1) (hK Complex.I) hJ hL hnd (h₁.eventually hG) (h₂.const_mul_atTop two_pos) (v := v)
    fun z ↦ ((hgv z).comp h₂).congr' (hl.mono fun q hq ↦ (hq.2 _).symm)
  have h0 := TendstoLocallyUniformly.eventually_eq_zero_of_apply_add_smul_eq
    (w := fun q z ↦ (g q.1 ∘ φ) (z + (2 * q.2, 0)))
    (hd.congr fun q z ↦ (fderiv_comp_add_right _).symm)
    ((hv.contDiff_nat 1).continuous_fderiv one_ne_zero).continuousAt hm ha (by
      have hslice : ∀ᶠ R in atTop, m (g R (φ (z₀ + (2 * R, 0)))) = m (v z₀) := by
        filter_upwards [hξm, eventually_ge_atTop 0, eventually_ge_atTop (1 - z₀.1)] with R h h0 hz
        exact (endConstraint_eq_zero_iff hu.periodic hv.periodic h0 (by linarith) (ξ R)).1 h
      filter_upwards [hl, h₁.eventually hslice, h₂.eventually hslice] with q hq hq₁ hq₂
      simp only [comp_apply, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, hadd]
      rw [hq₁, hq.2, hq₂])
  rw [eventually_inf_principal, prod_atTop_atTop_eq, eventually_atTop_prod_self] at h0
  obtain ⟨R₀, hR₀⟩ := h0
  refine ⟨R₀, fun R hR R' hR' h ↦ ?_⟩
  rcases le_total R' R with hle | hle
  · linarith [hR₀ R R' hR.le hR'.le ⟨hle, h⟩]
  · linarith [hR₀ R' R hR'.le hR.le ⟨hle, fun z ↦ (h z).symm⟩]

end Data

variable {u v : C(ℝ × ℝ, V)}

/-- **Floer planes near the broken plane are glued ones**, in the form of neighbourhoods. Let `ξ_R`
be the only small solutions of the Floer equation near the pre-glued planes that satisfy the end
constraint. There are neighbourhoods `U` of `u` and `W` of `v` such that, for large `R`, every Floer
plane `w` in `U` asymptotic to `x₁` whose end, translated by `2R`, lies in `W` is `w_{R'} + ξ_{R'}`
for some `R'` with `|R' - R| ≤ 1`. -/
private theorem exists_nhds_forall_exists_eq_preglueEnd_add_continuousValue (hp : 2 < p)
    (hpt : p ≠ ∞) (hH : Periodic H 1) (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v) {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ}
    (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r)
    {ξ : ℝ → W1p V univ cylindricalWeight p}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V univ cylindricalWeight p,
      endConstraint p z₀ m R η = 0 → ‖η‖ ≤ r →
      (∀ᵐ z ∂areaMeasure univ cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
            ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
          (J z (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
              ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z
            (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) → η = ξ R) :
    ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ, ∀ w : ω.floerPlaneSpace (positive.perturbation H) J B x₁,
      ∀ R ≥ ρ, w.val ∈ U →
      translationFlow ((1, 0) : ℝ × ℝ) (2 * R) (w.val.comp positive.realEndLift) ∈ W →
        ∃ R' : ℝ, |R' - R| ≤ 1 ∧ ∀ z, w.val z = preglueEnd x u v R' z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R') z := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs τ
  have hKH (w : ℂ) (y : V) (_ : w ≠ 0) (hw : max T₀ 2 ≤ (positive.endCoord w).re) :
      positive.perturbation H w y = H (positive.endCoord w).im y • positive.endAngularForm w :=
    perturbation_eq_smul_endAngularForm (by simpa using (le_max_right _ _).trans hw) y
  have hJeq' (ζ : ℝ × ℝ) (hζ : max T₀ 2 ≤ ζ.1) := hJeq ζ ((le_max_left _ _).trans hζ)
  have hJet (t : ℝ) (y : V) (hy : y ∈ B) := ω.tames_endStructure_of_eq (fun z ↦ hJt z y hy) hJeq t
  have hJe := contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le)
    (hJ.of_le (hle (n := 2)))
  obtain ⟨hx, hx₁⟩ := hv.hasDerivAt_ends (hHs.of_le (hle (n := 2))) hH hJe
    (periodic_endStructure_of_eq hJeq) hB hJet hL hnd
  obtain ⟨κ, hκ, C, hux, hvx, hvp⟩ :=
    hu.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp hv hH hHs hJ hJeq hB hJt hL hnd
  have hs {y : ℝ → V} {w : ℝ × ℝ → V} (hw : ω.IsFloerPlane (positive.perturbation H) J B y w) :=
    hw.contDiff_of_contDiff ((hK 1).of_le (by simp)) ((hK Complex.I).of_le (by simp)) hJ
  -- Pairs of a plane and a parameter, filtered by the convergence to the broken plane.
  let l : Filter (ω.floerPlaneSpace (positive.perturbation H) J B x₁ × ℝ) :=
    comap (fun q ↦ q.1.val) (𝓝 u) ⊓ comap (fun q ↦ translationFlow ((1, 0) : ℝ × ℝ) (2 * q.2)
      (q.1.val.comp positive.realEndLift)) (𝓝 v) ⊓ comap Prod.snd atTop
  have hR : Tendsto Prod.snd l atTop := tendsto_comap.mono_left inf_le_right
  have hwu : TendstoLocallyUniformly (fun q z ↦ q.1.val z) u l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (tendsto_comap.mono_left (inf_le_left.trans inf_le_left))
  have hwv : TendstoLocallyUniformly (fun q z ↦
      (q.1.val ∘ realChart positive.cylindricalEndLift) (z + (2 * q.2, 0))) v l :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (tendsto_comap.mono_left (inf_le_left.trans inf_le_right))).congr fun q z ↦ by simp
  have hw (q : ω.floerPlaneSpace (positive.perturbation H) J B x₁ × ℝ) := isFloerPlane_val q.1
  obtain ⟨R', hR', h⟩ := exists_tendsto_eventually_eq_preglueEnd_add_continuousValue ω hH
    (hHs.of_le (hle (n := 3))) hL hB hnd isOpen_univ hJe.contDiffOn (subset_univ _) hJet
    (fun ζ hζ ↦ hJeq ζ hζ.le) (fun _ _ ↦ ⟨rfl, rfl⟩) hx hu.periodic (hu.asymptotic_mem hB.isClosed)
    hx₁ hv.right_periodic (hv.right_mem hB.isClosed) ((hs hu).of_le (hle (n := 2)))
    (hv.contDiff_nat 2) hv.periodic hκ hux hvx hvp hp hpt hm hr hξ hR
    (fun q ↦ (hs (hw q)).of_le (hle (n := 3)))
    (fun q z ↦ (ω.floerOperator_eq_zero_iff J _ _ _ z).2 ((hw q).isComplexLinearMap z))
    (fun q _ _ ↦ (hw q).mem _) (.of_forall fun q ↦ ((hw q).hasDerivAt_and_tendsto_hamiltonianAction
      hKH hH hB hJt hJeq' hL hnd (hK 1) (hK Complex.I) hJ).2) hwu
    (IsFloerPlane.tendstoLocallyUniformly_fderiv hKH hH hB hJt hJeq' (hK 1) (hK Complex.I) hJ hw
      hu.contDiff fun z ↦ hwu.tendsto_at z) hwv
    (IsFloerPlane.tendstoLocallyUniformly_fderiv_comp_realChart_add hKH hH hB hJt hJeq' (hK 1)
      (hK Complex.I) hJ hL hnd (.of_forall hw) (hR.const_mul_atTop two_pos)
      fun z ↦ hwv.tendsto_at z)
  -- Read off the neighbourhoods and the threshold from a basis of the filter.
  obtain ⟨⟨⟨U, W⟩, ρ⟩, ⟨⟨hU, hW⟩, -⟩, hρ⟩ := ((((𝓝 u).basis_sets.comap _).inf
    ((𝓝 v).basis_sets.comap _)).inf (atTop_basis.comap Prod.snd)).eventually_iff.1
      (h.and (Metric.tendsto_nhds.1 hR' 1 one_pos))
  refine ⟨U, hU, W, hW, ρ, fun w R hRρ hwU hwW ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hρ (mem_inter (x := (w, R)) (mem_inter hwU hwW) hRρ)
  exact ⟨R' (w, R), by simpa [Real.dist_eq] using h₂.le, h₁⟩

/-- **The end of the moduli space from the glued family.** The topological part of
`TauCeti.SymplecticForm.exists_isOpenEmbedding_floerPlaneSpace`: a continuous family of different
glued planes `w_R + ξ_R`, with `ξ_R → 0`, that contains all Floer planes near the broken one is an
open embedding of a ray into the moduli space, and its limit is the broken plane. -/
private theorem exists_isOpenEmbedding_of_continuousOn_preglueEnd
    (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v) (hne : x ≠ x₁) (hx : Continuous x)
    {ξ : ℝ → W1p V univ cylindricalWeight p} (hξ : Tendsto ξ atTop (𝓝 0)) {a : ℝ} (ha : 1 ≤ a)
    (hξc : ContinuousOn ξ (Ioi a))
    (hG : ∀ R > a, ω.IsFloerPlane (positive.perturbation H) J B x₁ fun z ↦
      preglueEnd x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
    (hinj : ∀ R > a, ∀ R' > a,
      (∀ z, preglueEnd x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z =
        preglueEnd x u v R' z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R') z) → R = R')
    (hnear : ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
      ∀ w : ω.floerPlaneSpace (positive.perturbation H) J B x₁, ∀ R ≥ ρ, w.val ∈ U →
      translationFlow ((1, 0) : ℝ × ℝ) (2 * R) (w.val.comp positive.realEndLift) ∈ W →
        ∃ R' : ℝ, |R' - R| ≤ 1 ∧ ∀ z, w.val z = preglueEnd x u v R' z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R') z) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.floerPlaneSpace (positive.perturbation H) J B x₁),
      IsOpenEmbedding G ∧
      Tendsto (fun R ↦ (G R).val) atTop (𝓝 u) ∧
      Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) (2 * R)
        ((G R).val.comp positive.realEndLift)) atTop (𝓝 v) ∧
      Tendsto G atTop (cocompact _) ∧
      ∀ r : ℝ, ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
        ∀ w : ω.floerPlaneSpace (positive.perturbation H) J B x₁, ∀ R ≥ ρ, w.val ∈ U →
        translationFlow ((1, 0) : ℝ × ℝ) (2 * R) (w.val.comp positive.realEndLift) ∈ W →
          ∃ R' : Ioi R₀, r < R' ∧ G R' = w := by
  let G : Ioi a → ω.floerPlaneSpace (positive.perturbation H) J B x₁ := fun R ↦
    ⟨⟨_, (hG R R.property).contDiff.continuous⟩, mem_floerPlaneSpace.2 (hG R R.property)⟩
  have hval : Tendsto (Subtype.val : Ioi a → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  refine exists_isOpenEmbedding_of_injective (T := fun R (w : C(ℝ × ℝ, V)) ↦
      translationFlow ((1, 0) : ℝ × ℝ) (2 * R) (w.comp positive.realEndLift)) (G := G)
    (fun h ↦ hne (hu.asymptotic_unique (mem_floerPlaneSpace.1 h))) (fun R ↦ by fun_prop) ?_
    (fun R R' h ↦ Subtype.ext (hinj R R.property R' R'.property fun z ↦
      congrArg (fun w ↦ w.val z) h)) ?_ ?_ ?_
  · exact Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_preglueEnd_add_continuousValue ha hx hu.periodic u.continuous v.continuous
        hv.periodic hξc)) _
  · exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
      ((tendstoLocallyUniformly_preglueEnd_add_continuousValue hξ).comp_tendsto hval)
  · exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
      (((tendstoLocallyUniformly_preglueEnd_add_continuousValue_realChart (u := u) hu.periodic
        hv.periodic hξ).comp_tendsto hval).congr fun R z ↦ by simp [G])
  · obtain ⟨U, hU, W, hW, ρ, h⟩ := hnear
    refine ⟨U, hU, W, hW, ρ, fun w R hR hwU hwW ↦ ?_⟩
    obtain ⟨R', hR', hw⟩ := h w R hR hwU hwW
    exact ⟨R', hR', fun _ ↦ Subtype.ext (ContinuousMap.ext fun z ↦ (hw z).symm)⟩

/-- **A broken PSS plane is one end of the moduli space.** Let `H` be a smooth Hamiltonian of period
one with globally Lipschitz suspended Hamiltonian vector field, and `J(z, y)` a smooth family of
almost complex structures on the plane, equal to `J_e(t, y)` beyond the height `T₀` of the end. Let
`B` be a compact set on which `ω` tames `J` and in which all one-periodic orbits of `H` are
nondegenerate. Let `u` be a Floer plane asymptotic to `x`, for the perturbation of the positive PSS
plane given by `H`, and `v` a nonstationary connecting trajectory from `x` to `x₁`, both in a
compact set `B₀` of which `B` is a neighbourhood. Suppose that, for some `2 < p < ∞`, the linearized
operator `D_u` on `W^{1,p}(ℂ)` is bijective, and `D_v` on `W^{1,p}(ℝ × S¹)` is onto with a kernel of
dimension one. Then there is a family `G_R`, `R > R₀`, of Floer planes in `B` asymptotic to `x₁`
such that

* `G` is an open embedding of `(R₀, ∞)` into the moduli space
  `TauCeti.SymplecticForm.floerPlaneSpace`;
* as `R → ∞`, `G_R` converges to `u`, and its end, translated by `2R`, to `v`, locally uniformly,
  while the `G_R` leave every compact set of the moduli space;
* for every `r` there are neighbourhoods `U` of `u` and `W` of `v` such that every Floer plane `w`
  in `B` asymptotic to `x₁` that lies in `U` and whose end, translated by `2R` for some sufficiently
  large `R`, lies in `W` is `G_{R'}` for some `R' > r`. -/
theorem exists_isOpenEmbedding_floerPlaneSpace (hp : 2 < p) (hpt : p ≠ ∞) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {B₀ : Set V} (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
    (hu : ω.IsFloerPlane (positive.perturbation H) J B₀ x u)
    (hv : ω.IsConnectingTrajectory H Je B₀ x x₁ v) (hnv : ∃ s t, v (s, t) ≠ v (0, t))
    (hDu : Bijective (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u))
    (hDv : Surjective (ω.floerSobolevOperator p
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker = 1) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.floerPlaneSpace (positive.perturbation H) J B x₁),
      IsOpenEmbedding G ∧
      Tendsto (fun R ↦ (G R).val) atTop (𝓝 u) ∧
      Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) (2 * R)
        ((G R).val.comp positive.realEndLift)) atTop (𝓝 v) ∧
      Tendsto G atTop (cocompact _) ∧
      ∀ r : ℝ, ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
        ∀ w : ω.floerPlaneSpace (positive.perturbation H) J B x₁, ∀ R ≥ ρ, w.val ∈ U →
        translationFlow ((1, 0) : ℝ × ℝ) (2 * R) (w.val.comp positive.realEndLift) ∈ W →
          ∃ R' : Ioi R₀, r < R' ∧ G R' = w := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hKu := hu.mono (subset_of_mem_nhdsSet hB₀B)
  have hKv := hv.mono (subset_of_mem_nhdsSet hB₀B)
  have hJet (t : ℝ) (y : V) (hy : y ∈ B) := ω.tames_endStructure_of_eq (fun z ↦ hJt z y hy) hJeq t
  have hJe := contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le)
    (hJ.of_le (hle (n := 2)))
  have hHs2 : ContDiff ℝ 2 (uncurry H) := hHs.of_le (hle (n := 2))
  obtain ⟨hx, hx₁⟩ := hKv.hasDerivAt_ends hHs2 hH hJe (periodic_endStructure_of_eq hJeq) hB hJet hL
    hnd
  -- The action increases along `v`, so its ends are different.
  have hne : x ≠ x₁ := fun h ↦
    (hKv.hamiltonianAction_lt hHs2 hH hJe hB hJet hx hx₁ hnv).ne (congrArg _ h)
  -- Choose a hyperplane transverse to `v`, and glue.
  obtain ⟨z₀, hz₀⟩ := hv.exists_fderiv_apply_one_zero_ne_zero hnv
  have hm : innerSL ℝ (fderiv ℝ v z₀ (1, 0)) (fderiv ℝ v z₀ (1, 0)) ≠ 0 := by simpa using hz₀
  obtain ⟨r, hr, R₁, ξ, hξ0, hξc, hξ⟩ := exists_continuousOn_endConstraint_eq_zero_ae_floerConformal
    hp hpt hH hHs hJ hJeq hB hJt hL hnd hKu hKv hDu hDv hkv hm
  -- The glued maps are Floer planes in `B`.
  obtain ⟨r₂, hr₂, hmem⟩ := exists_pos_eventually_preglueEnd_add_continuousValue_mem hB₀ hu.mem
    hv.mem hu.tendstoUniformly hv.tendstoUniformly_atBot hB₀B p
  obtain ⟨ε, hε, hplane⟩ := exists_pos_forall_isFloerPlane_preglueEnd_add_continuousValue hH hHs hJ
    hJeq hB hJt hL hnd hKu hKv hp hpt
  have hG : ∀ᶠ R in atTop, ω.IsFloerPlane (positive.perturbation H) J B x₁ fun z ↦
      preglueEnd x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z := by
    filter_upwards [hmem, eventually_gt_atTop R₁, eventually_ge_atTop 1,
      hξ0.norm.eventually_le_const (u := min r₂ ε) (by simpa using ⟨hr₂, hε⟩)] with R hR hR₁ h1 hRr
    obtain ⟨h0, hrR, h⟩ := hξ R hR₁
    exact hplane R h1 _ (hRr.trans (min_le_right _ _)) (hR _ (hRr.trans (min_le_left _ _)))
      ((h _ h0 hrR).2 rfl)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 hG
  obtain ⟨R₃, hR₃⟩ := exists_forall_eq_of_preglueEnd_add_continuousValue_eq hH hHs hJ hJeq hB hJt hL
    hnd hKu hKv hne hm hξ0 ((eventually_gt_atTop R₁).mono fun R hR ↦ (hξ R hR).1) hG
  have hnear := exists_nhds_forall_exists_eq_preglueEnd_add_continuousValue hp hpt hH hHs hJ hJeq hB
    hJt hL hnd hKu hKv hm hr ((eventually_gt_atTop R₁).mono fun R hR η h0 hηr ↦
      ((hξ R hR).2.2 η h0 hηr).1)
  exact exists_isOpenEmbedding_of_continuousOn_preglueEnd hKu hKv hne
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hHs2 hx).continuous hξ0
    (a := max (max R₁ R₂) (max R₃ 1)) ((le_max_right _ _).trans (le_max_right _ _))
    (hξc.mono (Ioi_subset_Ioi ((le_max_left _ _).trans (le_max_left _ _))))
    (fun R hR ↦ hR₂ R (((le_max_right _ _).trans (le_max_left _ _)).trans hR.le))
    (fun R hR R' hR' ↦ hR₃ R (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR) R'
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR')) hnear

end SymplecticForm

end TauCeti
