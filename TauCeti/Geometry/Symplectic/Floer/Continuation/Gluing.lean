/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
public import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.ParameterTerm
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Pregluing
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.InfinitesimalTranslation
import TauCeti.Order.Filter.Group
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod.Subsingleton
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

/-!
# Gluing a Floer trajectory to a continuation cylinder

Let `(V, ω)` be a finite-dimensional symplectic vector space, let `H_{(s, t)}` be a homotopy from
the Hamiltonian `H₋` to `H₊` and `J_{(s, t)}` a family of almost complex structures, cylindrical
near the ends, with values `J₋` at the negative end. A *broken continuation cylinder* consists of a
nonstationary connecting trajectory `u` of `(H₋, J₋)` from `x₀` to `x` and a continuation cylinder
`v` from the orbit `x` of `H₋` to the orbit `x₁` of `H₊`. Suppose that both are regular and rigid:
the linearized operator `D_u` is onto with one-dimensional kernel, spanned by the infinitesimal
translation, and `D_v` is bijective. This file shows that the broken cylinder is the limit of a
continuous one-parameter family of continuation cylinders from `x₀` to `x₁`, at an end of the space
of such cylinders.

* **Glued cylinders as weak solutions.** Let `w_R = TauCeti.Floer.preglue x u v R` be the pre-glued
  maps. The translate of `w_R` by `R` is centred on `v`, and adding the translate of an element `ξ`
  of `W^{1,q}(ℝ × S¹, V)` gives a continuation cylinder from `x₀` to `x₁` exactly when `w_R + ξ`
  solves the Floer equation of the data `(H, J)(s - R, t)` almost everywhere
  (`TauCeti.SymplecticForm.`
  `preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_iff_ae_floer`).
* **Existence and uniqueness.** Fix a point `zu` and a functional `lu` with `lu (∂_s u zu) ≠ 0`. For
  large `R` exactly one `ξ_R` in a small ball of `W^{1,q}` with `lu (ξ_R (zu - (R, 0))) = 0` gives a
  continuation cylinder, and `ξ_R → 0` as `R → ∞`
  (`TauCeti.SymplecticForm.exists_tendsto_zero_forall_mem_connectingCylinderSet_iff`). This is the
  case of one datum of the same statement for a family of data `(H_p, J_p)` with a rigid solution
  `(p₀, v)`, where a parameter `p_R` is found together with `ξ_R`
  (`TauCeti.SymplecticForm.exists_tendsto_forall_mem_connectingCylinderSet_family_iff`).
* **Continuity.** Corrections `ξ_R` with this uniqueness property give glued cylinders `G_R` that
  depend continuously on `R` in the compact-open topology
  (`TauCeti.SymplecticForm.continuousOn_of_forall_mem_connectingCylinderSet_iff`). If the `ξ_R` tend
  to zero, the `G_R` converge to `v`, and their translates by `-2 R` to `u`
  (`TauCeti.SymplecticForm.`
  `exists_continuousOn_tendstoLocallyUniformly_of_forall_mem_connectingCylinderSet_iff`). The two
  steps shared with families of data are the passage to the limit in the glued maps under the
  constraint (`TauCeti.SymplecticForm.`
  `exists_norm_le_pointConstraint_eq_zero_of_tendstoLocallyUniformly`) and the convergence of glued
  maps with vanishing corrections (`TauCeti.SymplecticForm.`
  `exists_continuousMap_tendstoLocallyUniformly_preglue_add_continuousValue`).
* **The end.** For regular rigid `u` and `v` there is such a continuous family `G_R`. As
  `R → ∞` the `G_R` converge to `v` and their translates by `-2 R` converge to `u`, and they leave
  every compact subset of the space of continuation cylinders from `x₀` to `x₁`
  (`TauCeti.SymplecticForm.exists_continuousOn_connectingCylinderSpace_tendstoLocallyUniformly`).

Counting rigid continuation cylinders gives the continuation map between the Floer complexes of `H₋`
and `H₊`. That it commutes with the differentials is read off from the ends of the one-dimensional
spaces of continuation cylinders, which are broken cylinders; the ones considered here are those
that break at the negative end.

The proofs apply `TauCeti.SymplecticForm.`
`exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_add_comp_sub` to data
truncated outside a neighbourhood of a compact set in which `u` and `v` lie, for an equation with a
further term that depends on a parameter (`TauCeti.SymplecticForm.`
`exists_floerData_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_add`). For a family
of data this term is the difference of the equations at `p` and at `p₀`, and for one datum it is
zero, as is the parameter derivative on the one-point space of parameters. The continuity and the
convergence of the families for one datum are continued to families of data in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.Family`. The continuity follows from
uniqueness: if `R_n → R`, a subsequence of the `G_{R_n}` converges in `C¹` on compact sets to a
continuation cylinder, whose difference with the pre-glued map at `R` lies in the same ball of
`W^{1,q}` by Fatou's lemma and satisfies the constraint at `R`, so the limit is `G_R`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and on gluing.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11, on the
  spaces of solutions of the equation with `s`-dependent data and their ends.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (jet stripMeasure measurePreserving_add_strip)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {S : ℝ} {K K₀ : Set V}
  {u₀ u v : ℝ × ℝ → V} {x₀ x x₁ : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : ℝ}

section Weak

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp S u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hK : IsCompact K) (hJt : ∀ z, ∀ y ∈ K, ω.Tames (J z y))
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
  (hu : ω.IsConnectingTrajectory Hm Jm K x₀ x u)
  (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x x₁)
include hcyl hH hHper hJ hJper hK hJt hx hu hv

omit hJper hx in
/-- The derivatives of the trajectory and of the continuation cylinder are bounded. -/
private theorem exists_forall_norm_fderiv_le_of_mem :
    ∃ B, (∀ z, ‖fderiv ℝ u z‖ ≤ B) ∧ ∀ z, ‖fderiv ℝ v z‖ ≤ B := by
  obtain ⟨⟨E, hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨Bu, hBu⟩ := hu.exists_forall_norm_fderiv_le (hHm.of_le (by simp))
    (hcyl.periodic_hamiltonian_neg hHper) (hJm.of_le (by simp)) hK
    (hcyl.tames_almostComplex_neg hJt)
  obtain ⟨Bv, hBv⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hK hJt E
  exact ⟨max Bu Bv, fun z ↦ (hBu z).trans (le_max_left _ _),
    fun z ↦ (hBv v hvE z).trans (le_max_right _ _)⟩

omit hJper in
/-- The pre-glued map, centred on `v`, is a map with the ends `x₀` and `x₁` to which elements of
`W^{1,q}` can be added. -/
private theorem preglue_comp_add_properties (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ preglue x u v R (z + (R, 0))) ∧
      (∀ s t, preglue x u v R ((s, t + 1) + (R, 0)) = preglue x u v R ((s, t) + (R, 0))) ∧
      (∃ M, ∀ z, ‖fderiv ℝ (fun z ↦ preglue x u v R (z + (R, 0))) z (1, 0)‖ ≤ M) ∧
      TendstoUniformly (fun s t ↦ preglue x u v R ((s, t) + (R, 0))) x₀ atBot ∧
      TendstoUniformly (fun s t ↦ preglue x u v R ((s, t) + (R, 0))) x₁ atTop := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (preglue x u v R) :=
    (contDiff_uncurry_preglue_of_mem_connectingCylinderSet (hcyl.contDiff_endData_neg hJ hH).2 hx
      (mem_connectingCylinderSet_comp_snd_iff.2 hu) hv).comp (contDiff_prodMk_right R)
  have hwper := periodic_preglue_of_mem_connectingCylinderSet
    (mem_connectingCylinderSet_comp_snd_iff.2 hu) hv R
  obtain ⟨B, hBu, hBv⟩ := exists_forall_norm_fderiv_le_of_mem hcyl hH hHper hJ hK hJt hu hv
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_preglue_le (hw.of_le (by simp)) hwper hBu hBv
  refine ⟨hw.comp (contDiff_id.add contDiff_const), fun s t ↦ ?_, ⟨M, fun z ↦ ?_⟩, ?_, ?_⟩
  · simpa using hwper (s + R) t
  · rw [fderiv_comp_add_right]
    exact (ContinuousLinearMap.unit_le_opNorm _ (1, 0) (by simp)).trans (hM _)
  · simpa [tendstoUniformlyOn_univ] using (tendstoUniformlyOn_atBot_comp_add_const_iff R).2
      (tendstoUniformlyOn_univ.2 (tendstoUniformly_preglue_atBot (x := x) (v := v) (R := R)
        hu.tendstoUniformly_atBot))
  · simpa [tendstoUniformlyOn_univ] using (tendstoUniformlyOn_atTop_comp_add_const_iff R).2
      (tendstoUniformlyOn_univ.2 (tendstoUniformly_preglue_atTop (x := x) (u := u) (R := R)
        (mem_connectingCylinderSet.1 hv).2.2))

omit hJper in
/-- **Glued continuation cylinders are weak solutions for the translated data.** Let `H` be a smooth
homotopy and `J` a smooth family of almost complex structures, cylindrical near the ends, with `H`
of period one in `t` and `J` tamed by `ω` on the compact set `K`. Let `u` be a connecting trajectory
of `(H₋, J₋)` in `K` from `x₀` to `x`, and `v` a continuation cylinder in `K` from `x` to `x₁`,
between orbits. Let `(H', J')` be data with the same properties and the same ends, with `J'` also of
period one in `t`, such as `(H, J)` itself or a nearby member of a family of data. Let `2 < q < ∞`
and let `ξ ∈ W^{1,q}(ℝ × S¹, V)` be such that `w_R + ξ` takes values in `K`, where `w_R` is the
pre-glued map. Then the translate `(w_R + ξ)(s + R, t)` is a continuation cylinder from `x₀` to `x₁`
for `(H', J')` exactly when `w_R + ξ` solves the Floer equation of the translated data
`(H', J')(s - R, t)` almost everywhere. -/
theorem preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_iff_ae_floer
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℝ × ℝ → V → ℝ}
    (hcyl' : IsCylindricalNearEnds J' (fun _ _ ↦ 0) H' Jm Jp Hm Hp S u₀)
    (hH' : ContDiff ℝ (⊤ : ℕ∞) (uncurry H')) (hHper' : ∀ s t, H' (s, t + 1) = H' (s, t))
    (hJ' : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper' : ∀ s t, J' (s, t + 1) = J' (s, t)) (hJt' : ∀ z, ∀ y ∈ K, ω.Tames (J' z y))
    (hq : 2 < q) (hqt : q ≠ ∞)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
    {ξ : CylinderSobolev.W1p V q} (hmem : ∀ z, preglue x u v R z + continuousValue q ξ z ∈ K) :
    (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q ξ (z + (R, 0))) ∈
        ω.connectingCylinderSet J' (fun _ _ ↦ 0) H' K x₀ x₁ ↔
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J' (z - (R, 0)) (preglue x u v R z + continuousValue q ξ z)
              ).toLinearMap.toContinuousLinearMap
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H' (z - (R, 0)))
                  (preglue x u v R z + continuousValue q ξ z)) = 0 := by
  obtain ⟨hs, hper, ⟨M, hM⟩, hm, hp⟩ :=
    preglue_comp_add_properties hcyl hH hHper hJ hK hJt hx hu hv R
  have h := add_continuousValue_mem_connectingCylinderSet_iff_ae_floer_of_tendstoUniformly hcyl'
    hH' hJ' hJper' hK hJt' hHper' hx₀ hx₁ hq hqt hs hper hM hm hp
    (ξ := StripSobolev.translate q (testSection V) R ξ)
    (fun z ↦ by simpa only [continuousValue_translate hq hqt] using hmem (z + (R, 0)))
  simp only [continuousValue_translate hq hqt] at h
  refine h.trans (Iff.trans (eventually_congr ?_)
    ((measurableEmbedding_addRight ((R, 0) : ℝ × ℝ)).ae_map_iff.symm.trans
      (by rw [(measurePreserving_add_strip R).map_eq])))
  filter_upwards [StripSobolev.coeFn_translateLp R (ξ : Lp (V × V × V) q stripMeasure)] with z hz
  rw [StripSobolev.coe_translate, hz, fderiv_comp_add_right, add_sub_cancel_right]

omit hJper in
/-- **The ends of a glued Floer cylinder.** Let `u` be a connecting trajectory of `(H₋, J₋)` in `K`
from `x₀` to `x`, and `v` a continuation cylinder in `K` from `x` to `x₁`, between orbits, for the
data `(H, J)`, and let `η ∈ W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`. The translate `(w_R + η)(s + R, t)`
has the ends `x₀` and `x₁`, so if it is a Floer cylinder for some data `(H', J')`, then it is a
cylinder from `x₀` to `x₁`. -/
theorem preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_of_mem_floerCylinderSet
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℝ × ℝ → V → ℝ} (hq : 2 < q) (hqt : q ≠ ∞)
    {η : CylinderSobolev.W1p V q} {E : ℝ}
    (hη : (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
      ω.floerCylinderSet J' (fun _ _ ↦ 0) H' K E) :
    (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
      ω.connectingCylinderSet J' (fun _ _ ↦ 0) H' K x₀ x₁ := by
  obtain ⟨-, -, -, hm, hp⟩ := preglue_comp_add_properties hcyl hH hHper hJ hK hJt hx hu hv R
  have hdecay {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :=
    CylinderSobolev.tendstoUniformly_continuousValue hq hqt
      (StripSobolev.translate q (testSection V) R η) hl
  simp only [continuousValue_translate hq hqt] at hdecay
  exact mem_connectingCylinderSet.2 ⟨⟨E, hη⟩,
    by simpa only [add_zero, Pi.add_def] using hm.add (hdecay atBot_le_cocompact),
    by simpa only [add_zero, Pi.add_def] using hp.add (hdecay atTop_le_cocompact)⟩

omit hJper hHper hK hJt in
/-- **Limits of glued maps under the point constraint.** Let `u` be a connecting trajectory of
`(H₋, J₋)` from `x₀` to `x` and `v` a continuation cylinder from `x` to `x₁`, between orbits, and
let `2 < q < ∞`. Let `a n → R'`, and let `ξ n` lie in the ball of radius `r` of `W^{1,q}(ℝ × S¹, V)`
and satisfy the point constraint at `a n`. If the glued maps `(w_{a n} + ξ n)(s + a n, t)` are `C¹`
and converge with their derivatives, locally uniformly, to a `C²` map `f`, then `f` is the glued map
`(w_{R'} + η)(s + R', t)` of some `η` in the same ball that satisfies the point constraint at `R'`.
-/
theorem exists_norm_le_pointConstraint_eq_zero_of_tendstoLocallyUniformly (hq : 2 < q)
    (hqt : q ≠ ∞) {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {r R' : ℝ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 R')) {ξ : ℕ → CylinderSobolev.W1p V q} (hξr : ∀ n, ‖ξ n‖ ≤ r)
    (hξ0 : ∀ n, pointConstraint q (zu - (a n, 0)) lu (ξ n) = 0) {g : ℕ → ℝ × ℝ → V}
    (hgξ : ∀ n z,
      g n z = preglue x u v (a n) (z + (a n, 0)) + continuousValue q (ξ n) (z + (a n, 0)))
    (hg : ∀ n, ContDiff ℝ 1 (g n)) {f : ℝ × ℝ → V} (hf : ContDiff ℝ 2 f)
    (hlim : TendstoLocallyUniformly g f atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (g n)) (fderiv ℝ f) atTop) :
    ∃ η : CylinderSobolev.W1p V q, ‖η‖ ≤ r ∧ pointConstraint q (zu - (R', 0)) lu η = 0 ∧
      f = fun z ↦ preglue x u v R' (z + (R', 0)) + continuousValue q η (z + (R', 0)) := by
  obtain ⟨η, hηr, rfl, hη⟩ := exists_norm_le_eq_add_continuousValue_of_tendstoLocallyUniformly hq
    hqt ((contDiff_uncurry_preglue_of_mem_connectingCylinderSet (hcyl.contDiff_endData_neg hJ hH).2
      hx (mem_connectingCylinderSet_comp_snd_iff.2 hu) hv).of_le (by simp)) (.of_forall hξr) ha
    hgξ hg hf hlim hdlim
  refine ⟨η, hηr, ?_, rfl⟩
  -- The constraint passes to the limit, as the values converge along convergent points.
  rw [pointConstraint_apply]
  refine tendsto_nhds_unique ((lu.continuous.tendsto _).comp (hη (fun n ↦ zu - (a n, 0)) _
    (tendsto_const_nhds.sub (ha.prodMk_nhds tendsto_const_nhds))))
    (tendsto_const_nhds.congr fun n ↦ ?_)
  exact ((pointConstraint_apply _ _ _).symm.trans (hξ0 n)).symm

omit hJper hHper hK hJt in
/-- **Glued maps with vanishing corrections.** Let `u` be a connecting trajectory of `(H₋, J₋)` from
`x₀` to `x` and `v` a continuation cylinder from `x` to `x₁`, between orbits, and let the
corrections `ξ_R ∈ W^{1,q}(ℝ × S¹, V)` tend to zero as `R → ∞`. Then the glued maps
`G_R = (w_R + ξ_R)(s + R, t)` are continuous, and as `R → ∞` they converge to `v`, and the maps
`(s, t) ↦ G_R(s - 2 R, t)` to `u`, locally uniformly. -/
theorem exists_continuousMap_tendstoLocallyUniformly_preglue_add_continuousValue
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ0 : Tendsto ξ atTop (𝓝 0)) :
    ∃ G : ℝ → C(ℝ × ℝ, V),
      (∀ R z, G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0))) ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z - (2 * R, 0))) u atTop ∧
      TendstoLocallyUniformly (fun R ↦ ⇑(G R)) v atTop := by
  have hw := (contDiff_uncurry_preglue_of_mem_connectingCylinderSet (hcyl.contDiff_endData_neg hJ
    hH).2 hx (mem_connectingCylinderSet_comp_snd_iff.2 hu) hv).continuous
  let G : ℝ → C(ℝ × ℝ, V) := fun R ↦
    ⟨fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)),
      ((hw.comp (Continuous.prodMk_right R)).add (continuousValue q (ξ R)).continuous).comp
        (continuous_add_const _)⟩
  have hG (R : ℝ) (z : ℝ × ℝ) :
      G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)) := rfl
  refine ⟨G, hG, (tendstoLocallyUniformly_preglue_add_continuousValue_sub (x := x) (v := v)
    hξ0).congr fun R z ↦ ?_, tendstoLocallyUniformly_preglue_add_continuousValue_add hξ0⟩
  rw [hG, show z - (2 * R, 0) + (R, 0) = z - (R, 0) by ext <;> simp; ring]

omit hJper in
/-- **Continuity of the glued cylinders in the gluing parameter.** Let `H` be a smooth homotopy and
`J` a smooth family of almost complex structures, cylindrical near the ends, with `H` of period one
in `t` and `J` tamed by `ω` on the compact set `K`. Let `u` be a connecting trajectory of `(H₋, J₋)`
in `K` from `x₀` to `x`, and `v` a continuation cylinder in `K` from `x` to `x₁`, between orbits.
Let `2 < q < ∞`, and suppose that, for `R > R₀`, the correction `ξ_R` is the only `η` in a fixed
ball of `W^{1,q}` that satisfies the point constraint at `R` and for which the translate
`(w_R + η)(s + R, t)` is a continuation cylinder in `K` from `x₀` to `x₁`. Then the glued cylinders
`G_R = (w_R + ξ_R)(s + R, t)` depend continuously on `R > R₀` in the compact-open topology.

The hypothesis `hξ` is the conclusion of
`TauCeti.SymplecticForm.exists_tendsto_zero_forall_mem_connectingCylinderSet_iff`, so the family
found there is both continuous and characterized by uniqueness. -/
theorem continuousOn_of_forall_mem_connectingCylinderSet_iff (hq : 2 < q) (hqt : q ≠ ∞)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {r R₀ : ℝ} {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ R > R₀, pointConstraint q (zu - (R, 0)) lu (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
      ∀ η : CylinderSobolev.W1p V q, pointConstraint q (zu - (R, 0)) lu η = 0 → ‖η‖ ≤ r →
        ((fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ ↔ η = ξ R))
    {G : ℝ → C(ℝ × ℝ, V)}
    (hG : ∀ R > R₀, ∀ z,
      G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0))) :
    ContinuousOn G (Ioi R₀) := by
  have hmem {R : ℝ} (hR : R > R₀) : ⇑(G R) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ :=
    funext (hG R hR) ▸ ((hξ R hR).2.2 _ (hξ R hR).1 (hξ R hR).2.1).2 rfl
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hK hJt hx₀
    hx₁
  intro R' hR'
  refine tendsto_of_subseq_tendsto fun ρ hρ ↦ ?_
  obtain ⟨hρR, hρm⟩ := tendsto_nhdsWithin_iff.1 hρ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hρm
  -- A subsequence of the cylinders converges to a Floer cylinder `f`, with its derivatives.
  obtain ⟨φ, hφ, f, hf, hlim, hdlim⟩ := exists_subseq_tendstoLocallyUniformly_floerCylinderSet
    contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hK hJt
    fun n ↦ hE (hmem (hN (n + N) (Nat.le_add_left _ _)))
  refine ⟨fun n ↦ φ n + N, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ?_⟩
  set a : ℕ → ℝ := fun n ↦ ρ (φ n + N)
  have ha : Tendsto a atTop (𝓝 R') :=
    hρR.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have haR (n : ℕ) : a n > R₀ := hN _ (Nat.le_add_left _ _)
  -- By uniqueness `f` is the cylinder at `R'`.
  obtain ⟨η, hηr, hη0, rfl⟩ := exists_norm_le_pointConstraint_eq_zero_of_tendstoLocallyUniformly
    hcyl hH hJ hx hu hv hq hqt ha (fun n ↦ (hξ _ (haR n)).2.1) (fun n ↦ (hξ _ (haR n)).1)
    (fun n ↦ hG (a n) (haR n)) (fun n ↦ contDiff_of_mem_floerCylinderSet (hE (hmem (haR n))))
    (contDiff_of_mem_floerCylinderSet hf) hlim hdlim
  have hηξ : η = ξ R' := ((hξ R' hR').2.2 η hη0 hηr).1
    (preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_of_mem_floerCylinderSet hcyl hH
      hHper hJ hK hJt hx hu hv hq hqt hf)
  rwa [hηξ, ← funext (hG R' hR')] at hlim

omit hJper in
/-- **The family of glued cylinders.** Under the assumptions of
`TauCeti.SymplecticForm.continuousOn_of_forall_mem_connectingCylinderSet_iff`, let the corrections
`ξ_R` tend to zero as `R → ∞`. Then the glued cylinders `G_R = (w_R + ξ_R)(s + R, t)` are continuous
maps, which for `R > R₀` are continuation cylinders in `K` from `x₀` to `x₁` and depend continuously
on `R` in the compact-open topology. As `R → ∞`, the `G_R` converge to `v` and the maps
`(s, t) ↦ G_R(s - 2 R, t)` to `u`, locally uniformly. -/
theorem exists_continuousOn_tendstoLocallyUniformly_of_forall_mem_connectingCylinderSet_iff
    (hq : 2 < q) (hqt : q ≠ ∞)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {r R₀ : ℝ} {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ0 : Tendsto ξ atTop (𝓝 0))
    (hξ : ∀ R > R₀, pointConstraint q (zu - (R, 0)) lu (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
      ∀ η : CylinderSobolev.W1p V q, pointConstraint q (zu - (R, 0)) lu η = 0 → ‖η‖ ≤ r →
        ((fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ ↔ η = ξ R)) :
    ∃ G : ℝ → C(ℝ × ℝ, V),
      (∀ R z, G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0))) ∧
      ContinuousOn G (Ioi R₀) ∧
      (∀ R > R₀, ⇑(G R) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁) ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z - (2 * R, 0))) u atTop ∧
      TendstoLocallyUniformly (fun R ↦ ⇑(G R)) v atTop := by
  obtain ⟨G, hG, hGu, hGv⟩ :=
    exists_continuousMap_tendstoLocallyUniformly_preglue_add_continuousValue hcyl hH hJ hx hu hv hξ0
  exact ⟨G, hG, continuousOn_of_forall_mem_connectingCylinderSet_iff hcyl hH hHper hJ hK hJt hx hu
    hv hq hqt hx₀ hx₁ hξ fun R _ ↦ hG R,
    fun R hR ↦ funext (hG R) ▸ ((hξ R hR).2.2 _ (hξ R hR).1 (hξ R hR).2.1).2 rfl, hGu, hGv⟩

end Weak

section Family

variable {Mm Mp : ℝ≥0}
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp S u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x₀ 0))
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
  (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x 0))
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (x₁ 0))
include hcyl hH hHper hJ hJper hx₀ hnd₀ hx hnd hx₁ hnd₁

omit hx₀ hnd₀ hx hnd hx₁ hnd₁ in
/-- Truncated data near the compact set `K₀`. Before `-S` they do not depend on `s`, and there they
are the data of the negative end near `K₀`. -/
private theorem exists_truncated_floerData (hK₀ : IsCompact K₀) :
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (H' : ℝ × ℝ → V → ℝ), ContDiff ℝ 2 (uncurry J') ∧
      ContDiff ℝ 3 (uncurry H') ∧
      (∀ᶠ y in 𝓝ˢ K₀, ∀ z, J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
        H' z =ᶠ[𝓝 y] H z) ∧
      (Periodic (fun t ↦ J' (-S, t)) 1 ∧ Periodic (fun t ↦ H' (-S, t)) 1) ∧
      (∀ᶠ s in atBot, ∀ t, J' (s, t) = J' (-S, t) ∧ H' (s, t) = H' (-S, t)) ∧
      (∀ y ∈ K₀, ∀ t, J' (-S, t) =ᶠ[𝓝 y] (fun y ↦ (Jm t y).toLinearMap.toContinuousLinearMap) ∧
        H' (-S, t) =ᶠ[𝓝 y] Hm t) ∧
      ∃ A : ℝ≥0, (∀ z y, ‖J' z y‖ ≤ A) ∧ (∀ z y, ‖fderiv ℝ (J' z) y‖ ≤ A) ∧
        (∀ z, LipschitzWith A (fderiv ℝ (J' z))) ∧
        (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z) y‖ ≤ A) ∧
        ∀ z, LipschitzWith A (fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z)) := by
  obtain ⟨J', H', hJ', hH', hev, hdep, hA⟩ :=
    exists_floerData_eventually_eq_and_bounds (ω := ω) hcyl (hH.of_le (by simp)) hHper
      (hJ.of_le (by simp)) hJper hK₀
  have hJS (t : ℝ) := hcyl.almostComplex_eq_of_le_neg (-S, t) le_rfl
  have hHS (t : ℝ) := hcyl.hamiltonianT_eq_of_le_neg (-S, t) le_rfl
  refine ⟨J', H', hJ', hH', hev, ⟨fun t ↦ (hdep _ _ (hJper _ t) (hHper _ t)).1,
    fun t ↦ (hdep _ _ (hJper _ t) (hHper _ t)).2⟩, ?_, fun y hy t ↦ ?_, hA⟩
  · filter_upwards [eventually_le_atBot (-S)] with s hs t
    exact hdep _ _ (by rw [hcyl.almostComplex_eq_of_le_neg (s, t) hs, hJS])
      (by rw [hcyl.hamiltonianT_eq_of_le_neg (s, t) hs, hHS])
  · simpa only [hJS, hHS] using hev.self_of_nhdsSet y hy (-S, t)

/-- **Solutions near the pre-glued maps, for truncated data and with a parameter.** Let `H` be a
smooth homotopy and `J` a smooth family of almost complex structures, of period one in `t` and
cylindrical near the ends, with `J` tamed by `ω` on the compact set `K₀`, and let the suspended
vector fields of `H₋` and `H₊` be globally Lipschitz. Let `u` be a connecting trajectory of
`(H₋, J₋)` in `K₀` from `x₀` to `x` and `v` a continuation cylinder in `K₀` from `x` to `x₁`,
between nondegenerate orbits, let `D_u` be onto with one-dimensional kernel on `W^{1,q}(ℝ × S¹, V)`,
`2 < q < ∞`, and let `lu (∂_s u zu) ≠ 0`. Let `Φ : W^{1,q}(ℝ × S¹, V) × Λ → L^q(ℝ × S¹, V)` be a
further term, depending on a parameter in a finite-dimensional space `Λ`, which vanishes at
`(0, σ₀)` and has the strict derivative `(ξ, σ) ↦ ι σ` there, with `ι σ = 0` for `s < -T`, and
suppose that `(ξ, σ) ↦ D_v ξ + ι σ` is bijective.

Then there are data `(H', J')` that agree with `(H, J)` near `K₀`, such that, for large `R`, exactly
one pair `(ξ, σ)` in a ball around `(0, σ₀)` that satisfies the constraint at `R` makes `w_R + ξ` a
weak solution of the Floer equation of `(H', J')(s - R, t)` with the further term
`Φ(ξ(s + R, t), σ)(s - R, t)`, and its distance to `(0, σ₀)` is exponentially small in `R`. -/
theorem exists_floerData_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_add
    (hq : 2 < q) (hqt : q ≠ ∞) (hK₀ : IsCompact K₀) (hJt : ∀ z, ∀ y ∈ K₀, ω.Tames (J z y))
    (hu : ω.IsConnectingTrajectory Hm Jm K₀ x₀ x u)
    (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K₀ x x₁)
    (hsu : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u))
    (hku : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hm w.2) u).ker = 1)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {Φ : CylinderSobolev.W1p V q × Λ → Lp V q stripMeasure} {ι : Λ →L[ℝ] Lp V q stripMeasure}
    {σ₀ : Λ} {T : ℝ} (hΦ0 : Φ (0, σ₀) = 0)
    (hΦ : HasStrictFDerivAt Φ ((0 : CylinderSobolev.W1p V q →L[ℝ] Lp V q stripMeasure).coprod ι)
      (0, σ₀))
    (hι : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι σ z = 0)
    (hbv : Bijective ((ω.floerSobolevOperator q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v).coprod ι))
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) :
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (H' : ℝ × ℝ → V → ℝ),
      (∀ᶠ y in 𝓝ˢ K₀, ∀ z, J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
        H' z =ᶠ[𝓝 y] H z) ∧
      ∃ C r κ : ℝ, 0 < r ∧ 0 < κ ∧ ∀ᶠ R in atTop, ∃ y₀ : CylinderSobolev.W1p V q × Λ,
        pointConstraint q (zu - (R, 0)) lu y₀.1 = 0 ∧
          ‖y₀ - (0, σ₀)‖ ≤ C * Real.exp (-(κ * R)) ∧ ‖y₀ - (0, σ₀)‖ ≤ r ∧
          ∀ y : CylinderSobolev.W1p V q × Λ, pointConstraint q (zu - (R, 0)) lu y.1 = 0 →
            ‖y - (0, σ₀)‖ ≤ r →
            ((∀ᵐ z ∂stripMeasure,
              fderiv ℝ (preglue x u v R) z (1, 0) + ((y.1 : Lp (V × V × V) q stripMeasure) z).2.1 +
                  J' (z - (R, 0)) (preglue x u v R z + continuousValue q y.1 z)
                    (fderiv ℝ (preglue x u v R) z (0, 1) +
                      ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2) +
                ω.floerZerothOrder J' (fun _ _ ↦ 0) H' (z - (R, 0))
                  (preglue x u v R z + continuousValue q y.1 z) +
                Φ (StripSobolev.translate q (testSection V) R y.1, y.2) (z - (R, 0)) = 0) ↔
              y = y₀) := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨⟨E, hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  have hvK := mem_of_mem_floerCylinderSet hvE
  -- `memLp_jet_fderiv_apply_one_zero` asks for a finite-dimensional kernel.
  have : FiniteDimensional ℝ (ω.floerSobolevOperator q
    (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ Hm w.2) u).ker := .of_finrank_eq_succ hku
  obtain ⟨Qu, hQu⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional_ker hsu
  have hju := hu.memLp_jet_fderiv_apply_one_zero hq hqt (hHm.of_le (by simp))
    (hcyl.periodic_hamiltonian_neg hHper) (hJm.of_le (by simp))
    (hcyl.periodic_almostComplex_neg hJper) hK₀ (hcyl.tames_almostComplex_neg hJt) hLm hx₀ hnd₀ hx
    hnd (by rw [LinearMap.range_eq_top.2 hsu]; exact isClosed_univ)
  obtain ⟨κ, hκ, C, -, hue, hve, -⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken hcyl hH hHper hJ hJper hK₀
      hJt hLm hLp hx hnd hx₁ hnd₁ hx₀ hnd₀ hu hv
  obtain ⟨hue, hdue⟩ := hue.forall_mem_le_and_forall_mem_le_of_add_le (by simp) (by simp)
  obtain ⟨hve, hdve⟩ := hve.forall_mem_le_and_forall_mem_le_of_add_le (by simp) (by simp)
  obtain ⟨B, hBu, hBv⟩ := exists_forall_norm_fderiv_le_of_mem hcyl hH hHper hJ hK₀ hJt hu hv
  -- Truncate the data outside a neighbourhood of `K₀`.
  obtain ⟨J', H', hJ', hH', hev, ⟨hJp, hHp⟩, hend, hdu, A, hJC, hJ'K, hJ'L, hG'K, hG'L⟩ :=
    exists_truncated_floerData (ω := ω) hcyl hH hHper hJ hJper hK₀
  have hdu' (z : ℝ × ℝ) := hdu _ (hu.mem z) z.2
  have hdv (z : ℝ × ℝ) := hev.self_of_nhdsSet _ (hvK z) z
  have hxX (t : ℝ) := ω.hamiltonianVectorField_congr_of_eventuallyEq
    (hdu _ (hu.right_mem hK₀.isClosed t) t).2
  simp only [← hxX] at hdue hdve
  rw [← ω.floerSobolevOperator_congr_data_of_eventuallyEq q u (fun z ↦ (hdu' z).1) (fun _ ↦ .rfl)
    fun z ↦ (hdu' z).2] at hQu hku
  rw [← ω.floerSobolevOperator_congr_data_of_eventuallyEq q v (fun z ↦ (hdv z).1) (fun _ ↦ .rfl)
    fun z ↦ (hdv z).2] at hbv
  obtain ⟨C', r, hr, hξ⟩ :=
    ω.exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_add_comp_sub
      hq hqt (J := fun t ↦ J' (-S, t)) (H := fun t ↦ H' (-S, t)) (Jv := J') (Ksv := fun _ _ ↦ 0)
      (Ktv := H') hJp hHp (fun t ↦ hxX t ▸ hx t) hu.right_periodic (hu.contDiff_nat 3)
      (contDiff_of_mem_floerCylinderSet hvE) hu.periodic (periodic_of_mem_floerCylinderSet hvE)
      hκ (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hBu z))
      (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hBv z))
      hue hdue hve hdve (hJ'.of_le one_le_two) contDiff_const (hH'.of_le (by norm_num)) hJC hJ'K
      hJ'L hG'K hG'L (hend.mono fun s hs t ↦ ⟨(hs t).1, rfl, (hs t).2⟩)
      (fun z ↦ (ω.floerOperator_congr_data_of_eventuallyEq u (hdu' z).1.eq_of_nhds .rfl
        (hdu' z).2).trans (hu.floerOperator_eq_zero z))
      (fun z ↦ (ω.floerOperator_congr_data_of_eventuallyEq v (hdv z).1.eq_of_nhds .rfl
        (hdv z).2).trans ((ω.floerOperator_eq_zero_iff J _ H v z).2
          (isComplexLinearMap_of_mem_floerCylinderSet hvE z))) hju
      (ContinuousLinearMap.ext hQu) hku hΦ0 hΦ hι hbv hlu
  exact ⟨J', H', hev, C', r, κ, hr, hκ, hξ⟩

end Family

section ParametrizedExistence

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ} {O : Set P} {p₀ : P}

variable (hO : IsOpen O) (hp₀ : p₀ ∈ O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp S u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
include hp₀ hcyl in
/-- Let `T` be the part of the Floer equation near `v` that depends on the parameter. For large `R`
its translate by `R` is the part of the Floer equation near the pre-glued map `w_R` that depends on
the parameter, for the data translated by `R`: where the data depend on the parameter, `w_R` is the
translate of `v`. -/
private theorem ae_translate_floer_sub_eq (hq : 2 < q) (hqt : q ≠ ∞)
    {T : CylinderSobolev.W1p V q × P → Lp V q stripMeasure}
    (hT : ∀ y, y.2 ∈ O → T y =ᵐ[stripMeasure] fun z ↦
      (J y.2 z (v z + continuousValue q y.1 z)).toLinearMap.toContinuousLinearMap
          (fderiv ℝ v z (0, 1) + ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H y.2 z) (v z + continuousValue q y.1 z)) -
        (J p₀ z (v z + continuousValue q y.1 z)).toLinearMap.toContinuousLinearMap
          (fderiv ℝ v z (0, 1) + ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H p₀ z) (v z + continuousValue q y.1 z)))
    {R : ℝ} (hR : |S| + 1 < R) (y : CylinderSobolev.W1p V q × P) (hy : y.2 ∈ O) :
    ∀ᵐ z ∂stripMeasure, T (StripSobolev.translate q (testSection V) R y.1, y.2) (z - (R, 0)) =
      (J y.2 (z - (R, 0)) (preglue x u v R z + continuousValue q y.1 z)
        ).toLinearMap.toContinuousLinearMap
          (fderiv ℝ (preglue x u v R) z (0, 1) +
              ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H y.2 (z - (R, 0)))
              (preglue x u v R z + continuousValue q y.1 z)) -
        (J p₀ (z - (R, 0)) (preglue x u v R z + continuousValue q y.1 z)
          ).toLinearMap.toContinuousLinearMap
            (fderiv ℝ (preglue x u v R) z (0, 1) +
                ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H p₀ (z - (R, 0)))
                (preglue x u v R z + continuousValue q y.1 z)) := by
  have hsub (z : ℝ × ℝ) : z + (-R, 0) = z - (R, 0) := by ext <;> simp [sub_eq_add_neg]
  filter_upwards [(measurePreserving_add_strip (-R)).quasiMeasurePreserving.ae
    (hT (StripSobolev.translate q (testSection V) R y.1, y.2) hy),
    (measurePreserving_add_strip (-R)).quasiMeasurePreserving.ae
      (StripSobolev.coeFn_translateLp R (y.1 : Lp (V × V × V) q stripMeasure))] with z h₁ h₂
  rw [hsub] at h₁ h₂
  rw [h₁, StripSobolev.coe_translate, h₂, continuousValue_translate hq hqt, sub_add_cancel]
  by_cases hz : (z - (R, 0)).1 ∈ Ioo (-S) S
  · have hz1 : 1 < z.1 := by
      have h := hz.1
      have := le_abs_self S
      simp only [Prod.fst_sub] at h
      linarith
    rw [preglue_of_one_le hz1.le, fderiv_preglue_of_one_lt hz1]
  · obtain ⟨h₁, -, h₂⟩ := (hcyl _ hy).eq_of_notMem_Ioo (hcyl _ hp₀) hz
    rw [h₁, h₂, sub_self, sub_self]

variable [FiniteDimensional ℝ P] {Mm Mp : ℝ≥0}
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x₀ 0))
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
  (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x 0))
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (x₁ 0))
  (hq : 2 < q) (hqt : q ≠ ∞) (hK₀ : IsCompact K₀)
  (hu : ω.IsConnectingTrajectory Hm Jm K₀ x₀ x u)
  (hv : v ∈ ω.connectingCylinderSet (J p₀) (fun _ _ ↦ 0) (H p₀) K₀ x x₁)
  (hsu : Surjective (ω.floerSobolevOperator q
    (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u))
  (hku : Module.finrank ℝ (ω.floerSobolevOperator q
    (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ Hm w.2) u).ker = 1)
  (hbv : Bijective ((ω.floerSobolevOperator q
    (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H p₀) v).coprod
      (applyToLpL (ω.floerParameterDeriv
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H v p₀) q
          stripMeasure)))
  {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
include hO hp₀ hcyl hH hJ hHper hJper hLm hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hq hqt hK₀ hu hv hsu hku hbv
  hlu

/-- **Weak solutions of the family near the pre-glued maps.** For large `R`, exactly one pair
`(ξ, p)` in a ball around `(0, p₀)` that satisfies the constraint at `R` makes `w_R + ξ` a weak
solution of the Floer equation of the data at `p` translated by `R`, and its distance to `(0, p₀)`
is exponentially small in `R`. -/
private theorem exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_family
    (hJt : ∀ z, ∀ y ∈ K₀, ω.Tames (J p₀ z y)) :
    ∃ C r κ : ℝ, 0 < r ∧ 0 < κ ∧ Metric.closedBall p₀ r ⊆ O ∧
      ∀ᶠ R in atTop, ∃ y₀ : CylinderSobolev.W1p V q × P,
        pointConstraint q (zu - (R, 0)) lu y₀.1 = 0 ∧
        ‖y₀ - (0, p₀)‖ ≤ C * Real.exp (-(κ * R)) ∧ ‖y₀ - (0, p₀)‖ ≤ r ∧
        ∀ y : CylinderSobolev.W1p V q × P, pointConstraint q (zu - (R, 0)) lu y.1 = 0 →
          ‖y - (0, p₀)‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((y.1 : Lp (V × V × V) q stripMeasure) z).2.1 +
              (J y.2 (z - (R, 0)) (preglue x u v R z + continuousValue q y.1 z)
                ).toLinearMap.toContinuousLinearMap
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((y.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H y.2 (z - (R, 0)))
                    (preglue x u v R z + continuousValue q y.1 z)) = 0) ↔ y = y₀) := by
  have hH₀ := hH.contDiff_slice hp₀
  have hJ₀ := hJ.contDiff_slice hp₀
  obtain ⟨⟨E, hvE⟩, hvm, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet (hcyl p₀ hp₀)
    contDiff_const (hH₀.of_le (by simp)) (hJ₀.of_le (by simp)) (fun _ _ ↦ rfl) (hHper p₀ hp₀) hK₀
    hJt E
  have hv1 := contDiff_of_mem_floerCylinderSet (n := 1) hvE
  -- The part of the equation near `v` that depends on the parameter.
  obtain ⟨T, hT0, hdT, hT⟩ := exists_hasStrictFDerivAt_ae_eq_floer_sub (ω := ω) (q := q) hO hp₀ hcyl
    (hH.of_le (by simp)) (hJ.of_le (by simp)) hv1
    fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hM v hvE z)
  obtain ⟨J', H', hev, C, r₁, κ, hr₁, hκ, hξ⟩ :=
    exists_floerData_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_add
      (hcyl p₀ hp₀) hH₀ (hHper p₀ hp₀) hJ₀ (hJper p₀ hp₀) hLm hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hq hqt
      hK₀ hJt hu hv hsu hku (T := |S|) (hT0 0) hdT (fun σ ↦ by
        filter_upwards [coeFn_applyToLpL (memLp_floerParameterDeriv_of_isCylindricalNearEnds hO hcyl
          contDiffOn_const (hH.of_le (by simp)) (hJ.of_le (by simp)) hp₀ hv1 q) σ] with z hz h
        rw [hz, floerParameterDeriv_eq_zero_of_notMem_Icc hO hcyl hp₀ v fun h' ↦ h.not_ge h'.1,
          zero_apply]) hbv hlu
  -- Near the pre-glued maps the truncated data and the original ones give the same equation.
  obtain ⟨r₂, hr₂, hU⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK₀ hu.mem
    (mem_of_mem_floerCylinderSet hvE) hu.tendstoUniformly_atTop hvm hev q
  obtain ⟨r₃, hr₃, hO₃⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp₀)
  refine ⟨C, min r₁ (min r₂ r₃), κ, by positivity, hκ, (Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans (min_le_right _ _))).trans hO₃, ?_⟩
  filter_upwards [hξ, hU, eventually_gt_atTop (|S| + 1),
    (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ).eventually
      (ge_mem_nhds (show 0 < min r₁ (min r₂ r₃) by positivity))]
    with R ⟨y₀, h0, hye, _, h⟩ hRU hRS hR
  refine ⟨y₀, h0, hye, hye.trans hR, fun y hy hyr ↦ Iff.trans (eventually_congr ?_)
    (h y hy (hyr.trans (min_le_left _ _)))⟩
  have hyr' := hyr.trans (min_le_right _ _)
  have hyO : y.2 ∈ O := hO₃ (mem_closedBall_iff_norm.2
    ((norm_snd_le (y - (0, p₀))).trans (hyr'.trans (min_le_right _ _))))
  have hy₁ : ‖y.1‖ ≤ r₂ := by
    simpa using (norm_fst_le (y - (0, p₀))).trans (hyr'.trans (min_le_left _ _))
  filter_upwards [ae_translate_floer_sub_eq (x := x) (u := u) hp₀ hcyl hq hqt hT hRS y hyO]
    with z hz
  obtain ⟨hJz, hHz⟩ := hRU y.1 hy₁ z (z - (R, 0))
  rw [hz, floerZerothOrder_def, ω.hamiltonianVectorField_congr_of_eventuallyEq hHz,
    hJz.eq_of_nhds, hamiltonianVectorField_const]
  refine iff_of_eq (congrArg (· = 0) ?_)
  simp only [map_sub, Pi.zero_apply]
  abel

/-- **The cylinders glued from a trajectory and a rigid solution of a family of data.** Let
`(J_p, H_p)` be homotopies of Floer data on the cylinder, smooth in `(p, z, x)` for `p` in an open
subset `O` of a finite-dimensional space `P`, of period one in `t` and cylindrical near the ends,
with radius and end data independent of `p`, let `J_p` be tamed by `ω` on the compact set `K`, and
let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz. Let `p₀ ∈ O`, let `u` be a
connecting trajectory of `(H₋, J₋)` from `x₀` to `x` and `v` a continuation cylinder for the data at
`p₀` from `x` to `x₁`, between nondegenerate orbits, with values in a compact set `K₀` of which `K`
is a neighbourhood. Let `2 < q < ∞`, let the linearized operator `D_u` on `W^{1,q}(ℝ × S¹, V)` be
onto with one-dimensional kernel, and let `(p₀, v)` be a regular and rigid solution of the family:
`(ξ, μ) ↦ D_v ξ + S μ`, where `S` is the parameter derivative of the family along `v`, is bijective
from `W^{1,q}(ℝ × S¹, V) × P` to `L^q(ℝ × S¹, V)`. Let `lu (∂_s u zu) ≠ 0`.

Then there are `r > 0`, with the closed ball of radius `r` around `p₀` contained in `O`, and pairs
`(ξ_R, p_R)`, tending to `(0, p₀)` as `R → ∞`, such that for large `R` the pair `(ξ_R, p_R)` is the
only `(η, p)` in the ball of radius `r` around `(0, p₀)` with `lu (η (zu - (R, 0))) = 0` for which
the translate `(w_R + η)(s + R, t)` of the corrected pre-glued map is a continuation cylinder in `K`
from `x₀` to `x₁` for the data at `p`. -/
theorem exists_tendsto_forall_mem_connectingCylinderSet_family_iff (hK : IsCompact K)
    (hJt : ∀ p ∈ O, ∀ z, ∀ y ∈ K, ω.Tames (J p z y)) (hK₀K : K ∈ 𝓝ˢ K₀) :
    ∃ r > 0, Metric.closedBall p₀ r ⊆ O ∧ ∃ (R₀ : ℝ) (y : ℝ → CylinderSobolev.W1p V q × P),
      Tendsto y atTop (𝓝 (0, p₀)) ∧
      ∀ R > R₀, pointConstraint q (zu - (R, 0)) lu (y R).1 = 0 ∧ ‖y R - (0, p₀)‖ ≤ r ∧
        ∀ η : CylinderSobolev.W1p V q × P, pointConstraint q (zu - (R, 0)) lu η.1 = 0 →
          ‖η - (0, p₀)‖ ≤ r →
          ((fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η.1 (z + (R, 0))) ∈
            ω.connectingCylinderSet (J η.2) (fun _ _ ↦ 0) (H η.2) K x₀ x₁ ↔ η = y R) := by
  have hsub := subset_of_mem_nhdsSet hK₀K
  obtain ⟨⟨E, hvE⟩, hvm, hvp⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨C, r₁, κ, hr₁, hκ, hO₁, hξ⟩ :=
    exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_family hO hp₀ hcyl hH hJ
      hHper hJper hLm hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hq hqt hK₀ hu hv hsu hku hbv hlu
      fun z y hy ↦ hJt p₀ hp₀ z y (hsub hy)
  obtain ⟨r₂, hr₂, hU⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK₀ hu.mem
    (mem_of_mem_floerCylinderSet hvE) hu.tendstoUniformly_atTop hvm hK₀K q
  obtain ⟨y, hy⟩ := Filter.skolem.1 hξ
  have hC := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    (hy.and (hU.and (hC.eventually (ge_mem_nhds (lt_min hr₁ hr₂)))))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
    hO₁, R₀, y, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (.of_forall fun _ ↦ norm_nonneg _) (hy.mono fun R hR ↦ hR.2.1) hC), fun R hR ↦ ?_⟩
  obtain ⟨⟨h0, hye, -, h⟩, hRU, hRC⟩ := hR₀ R (le_of_lt hR)
  refine ⟨h0, hye.trans hRC, fun η hη hηr ↦ ?_⟩
  have hηO : η.2 ∈ O := hO₁ (mem_closedBall_iff_norm.2
    ((norm_snd_le (η - (0, p₀))).trans (hηr.trans (min_le_left _ _))))
  have hη₁ : ‖η.1‖ ≤ r₂ := by
    simpa using (norm_fst_le (η - (0, p₀))).trans (hηr.trans (min_le_right _ _))
  rw [preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_iff_ae_floer (hcyl p₀ hp₀)
    (hH.contDiff_slice hp₀) (hHper p₀ hp₀) (hJ.contDiff_slice hp₀) hK (hJt p₀ hp₀) hx
    (hu.mono hsub) (mem_connectingCylinderSet.2 ⟨⟨E, floerCylinderSet_mono hsub le_rfl hvE⟩, hvm,
      hvp⟩) (hcyl _ hηO) (hH.contDiff_slice hηO) (hHper _ hηO) (hJ.contDiff_slice hηO)
    (hJper _ hηO) (hJt _ hηO) hq hqt hx₀ hx₁ (hRU η.1 hη₁)]
  exact h η hη (hηr.trans (min_le_left _ _))

end ParametrizedExistence

section End

variable {Mm Mp : ℝ≥0}
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp S u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x₀ 0))
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
  (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x 0))
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (x₁ 0))
include hcyl hH hHper hJ hJper hx₀ hnd₀ hx hnd hx₁ hnd₁

/-- **The cylinders glued from a trajectory and a rigid continuation cylinder.** Let `H` be a smooth
homotopy and `J` a smooth family of almost complex structures, of period one in `t` and cylindrical
near the ends, with `J` tamed by `ω` on the compact set `K`, and let the suspended vector fields of
`H₋` and `H₊` be globally Lipschitz. Let `u` be a connecting trajectory of `(H₋, J₋)` from `x₀` to
`x` and `v` a continuation cylinder from `x` to `x₁`, between nondegenerate orbits, with values in a
compact set `K₀` of which `K` is a neighbourhood. Let `2 < q < ∞`, let the linearized operator `D_u`
on `W^{1,q}(ℝ × S¹, V)` be onto with one-dimensional kernel and `D_v` bijective, and let
`lu (∂_s u zu) ≠ 0`.

Then there are `r > 0` and `ξ_R ∈ W^{1,q}(ℝ × S¹, V)`, tending to zero as `R → ∞`, such that for
large `R` the correction `ξ_R` is the only `η` with `‖η‖ ≤ r` and `lu (η (zu - (R, 0))) = 0` for
which the translate `(w_R + η)(s + R, t)` of the corrected pre-glued map is a continuation cylinder
in `K` from `x₀` to `x₁`. -/
theorem exists_tendsto_zero_forall_mem_connectingCylinderSet_iff
    (hq : 2 < q) (hqt : q ≠ ∞) (hK : IsCompact K) (hJt : ∀ z, ∀ y ∈ K, ω.Tames (J z y))
    (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hu : ω.IsConnectingTrajectory Hm Jm K₀ x₀ x u)
    (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K₀ x x₁)
    (hsu : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u))
    (hku : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hm w.2) u).ker = 1)
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v))
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) :
    ∃ r > 0, ∃ (R₀ : ℝ) (ξ : ℝ → CylinderSobolev.W1p V q), Tendsto ξ atTop (𝓝 0) ∧
      ∀ R > R₀, pointConstraint q (zu - (R, 0)) lu (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : CylinderSobolev.W1p V q, pointConstraint q (zu - (R, 0)) lu η = 0 → ‖η‖ ≤ r →
          ((fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
            ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ ↔ η = ξ R) := by
  -- This is the family over the one-point space of parameters, whose parameter derivative vanishes.
  have hsh : ContDiff ℝ (⊤ : ℕ∞) fun y : (Unit × (ℝ × ℝ)) × V ↦ (y.1.2, y.2) := by fun_prop
  have hbu : Bijective ((ω.floerSobolevOperator q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v).coprod
        (applyToLpL (ω.floerParameterDeriv
          (fun (_ : Unit) z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0)
            (fun _ ↦ H) v ()) q stripMeasure)) := by
    rw [Subsingleton.elim (applyToLpL _ q stripMeasure) 0]
    exact (ContinuousLinearMap.bijective_coprod_zero_iff _).2 hbv
  obtain ⟨r, hr, -, R₀, y, hy0, hy⟩ := exists_tendsto_forall_mem_connectingCylinderSet_family_iff
    (J := fun _ ↦ J) (H := fun _ ↦ H) isOpen_univ (mem_univ ()) (fun _ _ ↦ hcyl)
    (hH.comp hsh).contDiffOn (hJ.comp hsh).contDiffOn (fun _ _ ↦ hHper) (fun _ _ ↦ hJper) hLm hLp
    hx₀ hnd₀ hx hnd hx₁ hnd₁ hq hqt hK₀ hu hv hsu hku hbu hlu hK (fun _ _ ↦ hJt) hK₀K
  refine ⟨r, hr, R₀, fun R ↦ (y R).1, (continuous_fst.tendsto _).comp hy0, fun R hR ↦
    ⟨(hy R hR).1, by simpa using (norm_fst_le (y R - (0, ()))).trans (hy R hR).2.1,
      fun η hη hηr ↦ ?_⟩⟩
  refine ((hy R hR).2.2 (η, ()) hη (by simpa using hηr)).trans ?_
  exact ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h rfl⟩

/-- **A broken continuation cylinder is approached along an end of the space of continuation
cylinders.** Let `H` be a smooth homotopy and `J` a smooth family of almost complex structures, of
period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set `K`, and
let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz. Let `u` be a nonstationary
connecting trajectory of `(H₋, J₋)` from `x₀` to `x` and `v` a continuation cylinder from `x` to
`x₁`, between nondegenerate orbits, with values in a compact set `K₀` of which `K` is a
neighbourhood. For some `2 < q < ∞` let the linearized operator `D_u` on `W^{1,q}(ℝ × S¹, V)` be
onto with one-dimensional kernel and `D_v` bijective.

Then there are continuation cylinders `G_R` in `K` from `x₀` to `x₁`, depending continuously on
`R > R₀` in the compact-open topology, such that, as `R → ∞`, the maps `(s, t) ↦ G_R(s - 2 R, t)`
converge to `u` and the `G_R` to `v`, locally uniformly. The `G_R` leave every compact set of
continuation cylinders from `x₀` to `x₁`. -/
theorem exists_continuousOn_connectingCylinderSpace_tendstoLocallyUniformly
    (hq : 2 < q) (hqt : q ≠ ∞) (hK : IsCompact K) (hJt : ∀ z, ∀ y ∈ K, ω.Tames (J z y))
    (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hu : ω.IsConnectingTrajectory Hm Jm K₀ x₀ x u) (hnu : ∃ s t, u (s, t) ≠ u (0, t))
    (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K₀ x x₁)
    (hsu : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) u))
    (hku : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ Hm w.2) u).ker = 1)
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v)) :
    ∃ (R₀ : ℝ) (G : ℝ → C(ℝ × ℝ, V)), ContinuousOn G (Ioi R₀) ∧
      (∀ R > R₀, G R ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x₀ x₁) ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z - (2 * R, 0))) u atTop ∧
      TendstoLocallyUniformly (fun R ↦ ⇑(G R)) v atTop ∧
      ∀ C ⊆ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H K x₀ x₁, IsCompact C →
        ∀ᶠ R in atTop, G R ∉ C := by
  have hsub := subset_of_mem_nhdsSet hK₀K
  obtain ⟨⟨E, hvE⟩, hvm, hvp⟩ := mem_connectingCylinderSet.1 hv
  have hv' : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x x₁ :=
    mem_connectingCylinderSet.2 ⟨⟨E, floerCylinderSet_mono hsub le_rfl hvE⟩, hvm, hvp⟩
  -- Choose a hyperplane transverse to `u`.
  obtain ⟨zu, hzu⟩ := hu.exists_fderiv_apply_one_zero_ne_zero hnu
  obtain ⟨r, -, R₀, ξ, hξ0, hξ⟩ := exists_tendsto_zero_forall_mem_connectingCylinderSet_iff hcyl hH
    hHper hJ hJper hLm hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hq hqt hK hJt hK₀ hK₀K hu hv hsu hku hbv
    (zu := zu) (lu := innerSL ℝ (fderiv ℝ u zu (1, 0))) (by simpa using hzu)
  obtain ⟨G, -, hGc, hGmem, hGu, hGv⟩ :=
    exists_continuousOn_tendstoLocallyUniformly_of_forall_mem_connectingCylinderSet_iff hcyl hH
      hHper hJ hK hJt hx (hu.mono hsub) hv' hq hqt hx₀ hx₁ hξ0 hξ
  refine ⟨R₀, G, hGc, fun R hR ↦ mem_connectingCylinderSpace.2 (hGmem R hR), hGu, hGv,
    fun C hCs hC ↦ ?_⟩
  -- A limit point of the family in `C` would be `v`, which starts at `x` and not at `x₀`.
  by_contra hcon
  let v' : C(ℝ × ℝ, V) := ⟨v, (contDiff_of_mem_floerCylinderSet (n := 0) hvE).continuous⟩
  have hvC : v' ∈ C := hC.isClosed.mem_of_frequently_of_tendsto
    (by simpa [Filter.Frequently] using hcon)
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hGv)
  have hx₀x : x₀ = x := funext fun t ↦ tendsto_nhds_unique
    ((mem_connectingCylinderSet.1 (mem_connectingCylinderSpace.1 (hCs hvC))).2.1.tendsto_at t)
    (hvm.tendsto_at t)
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  exact (hu.hamiltonianAction_lt (hHm.of_le (by simp)) (hcyl.periodic_hamiltonian_neg hHper)
    (hJm.of_le (by simp)) hK₀
    (hcyl.tames_almostComplex_neg fun z y hy ↦ hJt z y (hsub hy)) hx₀ hx hnu).ne
      (congrArg _ hx₀x)

end End

end TauCeti.SymplecticForm
