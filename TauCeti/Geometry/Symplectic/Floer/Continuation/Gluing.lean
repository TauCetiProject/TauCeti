/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Constraint
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ZeroSet
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.InfinitesimalTranslation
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
  (`TauCeti.SymplecticForm.exists_tendsto_zero_forall_mem_connectingCylinderSet_iff`).
* **The end.** The glued cylinders `G_R` depend continuously on `R` in the compact-open topology. As
  `R → ∞` they converge to `v` and their translates by `-2 R` converge to `u`, and they leave every
  compact subset of the space of continuation cylinders from `x₀` to `x₁`
  (`TauCeti.SymplecticForm.exists_continuousOn_connectingCylinderSpace_tendstoLocallyUniformly`).

Counting rigid continuation cylinders gives the continuation map between the Floer complexes of `H₋`
and `H₊`. That it commutes with the differentials is read off from the ends of the one-dimensional
spaces of continuation cylinders, which are broken cylinders; the ones considered here are those
that break at the negative end.

The proofs apply `TauCeti.SymplecticForm.`
`exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_comp_sub` to data truncated
outside a neighbourhood of a compact set in which `u` and `v` lie. The continuity follows from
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

/-- A property holds almost everywhere on the strip exactly when it holds almost everywhere after a
translation in `s`. -/
private theorem ae_stripMeasure_comp_add_iff {P : ℝ × ℝ → Prop} (a : ℝ) :
    (∀ᵐ z ∂stripMeasure, P (z + (a, 0))) ↔ ∀ᵐ z ∂stripMeasure, P z := by
  refine ⟨fun h ↦ ?_, (measurePreserving_add_strip a).quasiMeasurePreserving.ae⟩
  refine ((measurePreserving_add_strip (-a)).quasiMeasurePreserving.ae h).mono fun z hz ↦ ?_
  simpa [add_assoc, Prod.mk_zero_zero] using hz

omit [FiniteDimensional ℝ V] in
/-- Let the `C¹` maps `g n` converge to the `C¹` map `f` with their derivatives, locally uniformly,
let `a n → c`, and let `W_R` be maps that are `C¹` jointly with `R`. Then the differences
`g n (z - (a n, 0)) - W_{a n} z` converge to `f (z - (c, 0)) - W_c z`, also along convergent
sequences of points, and so do their derivatives. -/
private theorem tendsto_comp_sub_sub_of_tendstoLocallyUniformly_fderiv {W : ℝ → ℝ × ℝ → V}
    (hW : ContDiff ℝ 1 (uncurry W)) {g : ℕ → ℝ × ℝ → V} {f : ℝ × ℝ → V}
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (hf : ContDiff ℝ 1 f)
    (hlim : TendstoLocallyUniformly g f atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (g n)) (fderiv ℝ f) atTop)
    {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    (∀ (y : ℕ → ℝ × ℝ) (z : ℝ × ℝ), Tendsto y atTop (𝓝 z) →
      Tendsto (fun n ↦ g n (y n - (a n, 0)) - W (a n) (y n)) atTop
        (𝓝 (f (z - (c, 0)) - W c z))) ∧
      ∀ z, Tendsto (fun n ↦ fderiv ℝ (fun z ↦ g n (z - (a n, 0)) - W (a n) z) z) atTop
        (𝓝 (fderiv ℝ (fun z ↦ f (z - (c, 0)) - W c z) z)) := by
  have hsub {y : ℕ → ℝ × ℝ} {z : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 z)) :
      Tendsto (fun n ↦ y n - (a n, 0)) atTop (𝓝 (z - (c, 0))) :=
    hy.sub (ha.prodMk_nhds tendsto_const_nhds)
  refine ⟨fun y z hy ↦ (hlim.tendsto_comp hf.continuous.continuousAt (hsub hy)).sub
    ((hW.continuous.tendsto (c, z)).comp (ha.prodMk_nhds hy)), fun z ↦ ?_⟩
  have hdW : Continuous fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (W p.1) p.2 :=
    Continuous.fderiv_one (f := fun (p : ℝ × (ℝ × ℝ)) z ↦ W p.1 z)
      (hW.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) continuous_snd
  have hfd {h : ℝ × ℝ → V} (hh : ContDiff ℝ 1 h) (b : ℝ) :
      fderiv ℝ (fun z ↦ h (z - (b, 0)) - W b z) z = fderiv ℝ h (z - (b, 0)) - fderiv ℝ (W b) z := by
    have hhb : DifferentiableAt ℝ (fun z ↦ h (z - (b, 0))) z :=
      (hh.comp (contDiff_id.sub contDiff_const)).differentiable one_ne_zero z
    have hWb : DifferentiableAt ℝ (W b) z :=
      (hW.comp (contDiff_prodMk_right b)).differentiable one_ne_zero z
    rw [fderiv_fun_sub hhb hWb, fderiv_comp_sub]
  simp only [hfd (hg _), hfd hf]
  exact (hdlim.tendsto_comp (hf.continuous_fderiv one_ne_zero).continuousAt
    (hsub tendsto_const_nhds)).sub ((hdW.tendsto (c, z)).comp (ha.prodMk_nhds tendsto_const_nhds))

/-- Let `g n` be the translates by `a n` of the maps `W_{a n} + ξ_n`, for maps `W_R` that are `C²`
jointly with `R` and `ξ_n` in a ball of `W^{1,q}`. If `a n → c` and the `g n` converge with their
derivatives, locally uniformly, to a `C²` map `f`, then `f` is the translate by `c` of `W_c + η` for
some `η` in the same ball, and the `ξ_n` converge to `η` along convergent sequences of points. -/
private theorem exists_norm_le_eq_add_continuousValue_of_tendstoLocallyUniformly (hq : 2 < q)
    (hqt : q ≠ ∞) {W : ℝ → ℝ × ℝ → V} (hW : ContDiff ℝ 2 (uncurry W))
    {ξ : ℕ → CylinderSobolev.W1p V q} {r : ℝ} (hr : ∀ n, ‖ξ n‖ ≤ r) {a : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) {g : ℕ → ℝ × ℝ → V} {f : ℝ × ℝ → V}
    (hgξ : ∀ n z, g n z = W (a n) (z + (a n, 0)) + continuousValue q (ξ n) (z + (a n, 0)))
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (hf : ContDiff ℝ 2 f)
    (hlim : TendstoLocallyUniformly g f atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (g n)) (fderiv ℝ f) atTop) :
    ∃ η : CylinderSobolev.W1p V q, ‖η‖ ≤ r ∧
      (f = fun z ↦ W c (z + (c, 0)) + continuousValue q η (z + (c, 0))) ∧
      ∀ (y : ℕ → ℝ × ℝ) (z : ℝ × ℝ), Tendsto y atTop (𝓝 z) →
        Tendsto (fun n ↦ continuousValue q (ξ n) (y n)) atTop (𝓝 (continuousValue q η z)) := by
  have hcv (n : ℕ) : ⇑(continuousValue q (ξ n)) = fun z ↦ g n (z - (a n, 0)) - W (a n) z :=
    funext fun z ↦ by rw [hgξ, sub_add_cancel, add_sub_cancel_left]
  have hWR (R : ℝ) : ContDiff ℝ 2 (W R) := hW.comp (contDiff_prodMk_right R)
  have hsh {n : ℕ∞} (b : ℝ) : ContDiff ℝ n fun z : ℝ × ℝ ↦ z - (b, 0) :=
    contDiff_id.sub contDiff_const
  obtain ⟨hlim₀, hlim₁⟩ := tendsto_comp_sub_sub_of_tendstoLocallyUniformly_fderiv
    (hW.of_le one_le_two) hg (hf.of_le one_le_two) hlim hdlim ha
  obtain ⟨η, hηr, hη⟩ := exists_norm_le_continuousValue_eq_of_tendsto hq hqt (.of_forall hr)
    (fun n ↦ hcv n ▸ ((hg n).comp (hsh (n := 1) _)).sub ((hWR _).of_le one_le_two))
    (f := fun z ↦ f (z - (c, 0)) - W c z) ((hf.comp (hsh (n := 2) _)).sub (hWR c))
    (fun z ↦ by simpa only [hcv] using hlim₀ (fun _ ↦ z) z tendsto_const_nhds)
    (fun z ↦ by simpa only [hcv] using hlim₁ z)
  refine ⟨η, hηr, funext fun z ↦ by simp [hη], fun y z hy ↦ ?_⟩
  simpa only [hcv, hη] using hlim₀ y z hy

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

omit hHper hJper hK hJt in
/-- The pre-glued maps are smooth, jointly with the gluing parameter. -/
private theorem contDiff_uncurry_preglue_of_mem :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry (preglue x u v)) := by
  obtain ⟨⟨E, hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤)
      (by simpa using (hcyl.contDiff_endData_neg hJ hH).2) hx).of_le (by simp)
  exact contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_uncurry_preglue hxs.contDiffAt
    hu.contDiff.contDiffAt (contDiff_of_mem_floerCylinderSet hvE).contDiffAt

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
    (contDiff_uncurry_preglue_of_mem hcyl hH hJ hx hu hv).comp (contDiff_prodMk_right R)
  obtain ⟨⟨E, hvE⟩, -, hvp⟩ := mem_connectingCylinderSet.1 hv
  have hwper := periodic_preglue (R := R) hu.right_periodic hu.periodic
    (periodic_of_mem_floerCylinderSet hvE)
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
      (tendstoUniformlyOn_univ.2 (tendstoUniformly_preglue_atTop (x := x) (u := u) (R := R) hvp))

/-- **Glued continuation cylinders are weak solutions for the translated data.** Let `H` be a smooth
homotopy and `J` a smooth family of almost complex structures, of period one in `t` and cylindrical
near the ends, with `J` tamed by `ω` on the compact set `K`. Let `u` be a connecting trajectory of
`(H₋, J₋)` in `K` from `x₀` to `x`, and `v` a continuation cylinder in `K` from `x` to `x₁`, between
orbits. Let `2 < q < ∞` and let `ξ ∈ W^{1,q}(ℝ × S¹, V)` be such that `w_R + ξ` takes values in `K`,
where `w_R` is the pre-glued map. Then the translate `(w_R + ξ)(s + R, t)` is a continuation
cylinder from `x₀` to `x₁` exactly when `w_R + ξ` solves the Floer equation of the translated data
`(H, J)(s - R, t)` almost everywhere. -/
theorem preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_iff_ae_floer
    (hq : 2 < q) (hqt : q ≠ ∞)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
    {ξ : CylinderSobolev.W1p V q} (hmem : ∀ z, preglue x u v R z + continuousValue q ξ z ∈ K) :
    (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q ξ (z + (R, 0))) ∈
        ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ ↔
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J (z - (R, 0)) (preglue x u v R z + continuousValue q ξ z)
              ).toLinearMap.toContinuousLinearMap
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H (z - (R, 0)))
                  (preglue x u v R z + continuousValue q ξ z)) = 0 := by
  obtain ⟨hs, hper, ⟨M, hM⟩, hm, hp⟩ :=
    preglue_comp_add_properties hcyl hH hHper hJ hK hJt hx hu hv R
  have h := add_continuousValue_mem_connectingCylinderSet_iff_ae_floer_of_tendstoUniformly hcyl hH
    hJ hJper hK hJt hHper hx₀ hx₁ hq hqt hs hper hM hm hp
    (ξ := StripSobolev.translate q (testSection V) R ξ)
    (fun z ↦ by simpa only [continuousValue_translate hq hqt] using hmem (z + (R, 0)))
  simp only [continuousValue_translate hq hqt] at h
  refine h.trans (Iff.trans (eventually_congr ?_) (ae_stripMeasure_comp_add_iff R))
  filter_upwards [StripSobolev.coeFn_translateLp R (ξ : Lp (V × V × V) q stripMeasure)] with z hz
  rw [StripSobolev.coe_translate, hz, fderiv_comp_add_right, add_sub_cancel_right]

omit hJper in
/-- The translate of `w_R + η` has the ends `x₀` and `x₁`, so it is a cylinder from `x₀` to `x₁` if
it is a Floer cylinder. -/
private theorem mem_connectingCylinderSet_of_mem_floerCylinderSet (hq : 2 < q) (hqt : q ≠ ∞)
    {η : CylinderSobolev.W1p V q} {E : ℝ}
    (hη : (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
      ω.floerCylinderSet J (fun _ _ ↦ 0) H K E) :
    (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
      ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ := by
  obtain ⟨-, -, -, hm, hp⟩ := preglue_comp_add_properties hcyl hH hHper hJ hK hJt hx hu hv R
  have hdecay {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :=
    CylinderSobolev.tendstoUniformly_continuousValue hq hqt
      (StripSobolev.translate q (testSection V) R η) hl
  simp only [continuousValue_translate hq hqt] at hdecay
  exact mem_connectingCylinderSet.2 ⟨⟨E, hη⟩,
    by simpa only [add_zero, Pi.add_def] using hm.add (hdecay atBot_le_cocompact),
    by simpa only [add_zero, Pi.add_def] using hp.add (hdecay atTop_le_cocompact)⟩

omit hJper in
/-- **Continuity of the glued cylinders in the gluing parameter.** If, for `R > R₀`, the correction
`ξ_R` is the only `η` in a fixed ball of `W^{1,q}` that satisfies the constraint at `R` and makes
`w_R + η` a continuation cylinder, then these cylinders depend continuously on `R` in the
compact-open topology. -/
private theorem continuousOn_of_forall_mem_connectingCylinderSet_iff (hq : 2 < q) (hqt : q ≠ ∞)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {r R₀ : ℝ} {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ R > R₀, pointConstraint q (zu - (R, 0)) lu (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
      ∀ η : CylinderSobolev.W1p V q, pointConstraint q (zu - (R, 0)) lu η = 0 → ‖η‖ ≤ r →
        ((fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ ↔ η = ξ R))
    {G : ℝ → C(ℝ × ℝ, V)}
    (hG : ∀ R z, G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0))) :
    ContinuousOn G (Ioi R₀) := by
  have hmem {R : ℝ} (hR : R > R₀) : ⇑(G R) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x₀ x₁ :=
    funext (hG R) ▸ ((hξ R hR).2.2 _ (hξ R hR).1 (hξ R hR).2.1).2 rfl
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
  obtain ⟨η, hηr, rfl, hη⟩ := exists_norm_le_eq_add_continuousValue_of_tendstoLocallyUniformly hq
    hqt ((contDiff_uncurry_preglue_of_mem hcyl hH hJ hx hu hv).of_le (by simp))
    (fun n ↦ (hξ _ (haR n)).2.1) ha (fun n ↦ hG (a n))
    (fun n ↦ contDiff_of_mem_floerCylinderSet (hE (hmem (haR n))))
    (contDiff_of_mem_floerCylinderSet hf) hlim hdlim
  have hη0 : pointConstraint q (zu - (R', 0)) lu η = 0 := by
    rw [pointConstraint_apply]
    refine tendsto_nhds_unique ((lu.continuous.tendsto _).comp (hη (fun n ↦ zu - (a n, 0)) _
      (tendsto_const_nhds.sub (ha.prodMk_nhds tendsto_const_nhds))))
      (tendsto_const_nhds.congr fun n ↦ ?_)
    exact ((pointConstraint_apply _ _ _).symm.trans (hξ _ (haR n)).1).symm
  have hηξ : η = ξ R' := ((hξ R' hR').2.2 η hη0 hηr).1
    (mem_connectingCylinderSet_of_mem_floerCylinderSet hcyl hH hHper hJ hK hJt hx hu hv hq hqt hf)
  rwa [hηξ, ← funext (hG R')] at hlim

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

/-- The trajectory and the continuation cylinder converge to the orbit between them exponentially,
at a common rate. -/
private theorem exists_pos_eventually_norm_sub_le_exp_of_mem
    (hK : IsCompact K) (hJt : ∀ z, ∀ y ∈ K, ω.Tames (J z y))
    (hu : ω.IsConnectingTrajectory Hm Jm K x₀ x u)
    (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x x₁) :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C * Real.exp (κ * s) := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨κ₁, hκ₁, C₁, R₁, h₁⟩ := hu.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp
    (hHm.of_le (by simp)) (hcyl.periodic_hamiltonian_neg hHper) (hJm.of_le (by simp))
    (hcyl.periodic_almostComplex_neg hJper) hK (hcyl.tames_almostComplex_neg hJt) hLm hx₀ hnd₀ hx
    hnd
  obtain ⟨κ₂, hκ₂, C₂, R₂, h₂⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl hH hHper hJ
      hJper hK hJt hLm hLp hx hnd hx₁ hnd₁ hv
  -- Weaken both estimates to the smaller rate and the larger constant.
  have hle {κ' C' : ℝ} (hκ' : min κ₁ κ₂ ≤ κ') (hC' : C' ≤ max |C₁| |C₂|) (s : ℝ) :
      C' * Real.exp (-(κ' * |s|)) ≤ max |C₁| |C₂| * Real.exp (-(min κ₁ κ₂ * |s|)) := by
    gcongr
  have hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ + ‖fderiv ℝ u (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
        max |C₁| |C₂| * Real.exp (-(min κ₁ κ₂ * s)) := by
    filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using ((h₁ s t ht).2 hs).trans
      (hle (min_le_left _ _) ((le_abs_self _).trans (le_max_left _ _)) s)
  have hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ + ‖fderiv ℝ v (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
        max |C₁| |C₂| * Real.exp (min κ₁ κ₂ * s) := by
    filter_upwards [eventually_le_atBot (-R₂), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using ((h₂ s t ht).1 hs).trans
      (hle (min_le_right _ _) ((le_abs_self _).trans (le_max_right _ _)) s)
  exact ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|,
    hue.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _),
    hue.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _),
    hve.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _),
    hve.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _)⟩

omit hx₀ hnd₀ hx hnd hx₁ hnd₁ in
/-- Truncated data near the compact set `K₀`. Before `-S` they do not depend on `s`, and there they
are the data of the negative end near `K₀`. -/
private theorem exists_truncated_floerData (hK₀ : IsCompact K₀) :
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (H' : ℝ × ℝ → V → ℝ), ContDiff ℝ 2 (uncurry J') ∧
      ContDiff ℝ 3 (uncurry H') ∧
      (∀ᶠ y in 𝓝ˢ K₀, ∀ z, J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
        H' z =ᶠ[𝓝 y] H z) ∧
      (ContDiff ℝ 1 (uncurry fun t ↦ J' (-S, t)) ∧ ContDiff ℝ 2 (uncurry fun t ↦ H' (-S, t))) ∧
      (Periodic (fun t ↦ J' (-S, t)) 1 ∧ Periodic (fun t ↦ H' (-S, t)) 1) ∧
      (∀ᶠ s in atBot, ∀ t, J' (s, t) = J' (-S, t) ∧ H' (s, t) = H' (-S, t)) ∧
      (∀ y ∈ K₀, ∀ t, J' (-S, t) =ᶠ[𝓝 y] (fun y ↦ (Jm t y).toLinearMap.toContinuousLinearMap) ∧
        H' (-S, t) =ᶠ[𝓝 y] Hm t) ∧
      ∃ A : ℝ≥0, (∀ z y, ‖J' z y‖ ≤ A) ∧ (∀ z y, ‖fderiv ℝ (J' z) y‖ ≤ A) ∧
        (∀ z, LipschitzWith A (fderiv ℝ (J' z))) ∧
        (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z) y‖ ≤ A) ∧
        ∀ z, LipschitzWith A (fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z)) := by
  obtain ⟨J', H', hJ', hH', hev, hdep, hA⟩ :=
    exists_floerData_eventually_eq_and_bounds (ω := ω) hcyl hH hHper hJ hJper hK₀
  have hJS (t : ℝ) := hcyl.almostComplex_eq_of_le_neg (-S, t) le_rfl
  have hHS (t : ℝ) := hcyl.hamiltonianT_eq_of_le_neg (-S, t) le_rfl
  have hslice {n : ℕ∞} : ContDiff ℝ n fun p : ℝ × V ↦ (((-S, p.1) : ℝ × ℝ), p.2) := by fun_prop
  refine ⟨J', H', hJ', hH', hev, ⟨(hJ'.of_le one_le_two).comp hslice,
    (hH'.of_le (by norm_num)).comp hslice⟩, ⟨fun t ↦ (hdep _ _ (hJper _ t) (hHper _ t)).1,
    fun t ↦ (hdep _ _ (hJper _ t) (hHper _ t)).2⟩, ?_, fun y hy t ↦ ?_, hA⟩
  · filter_upwards [eventually_le_atBot (-S)] with s hs t
    exact hdep _ _ (by rw [hcyl.almostComplex_eq_of_le_neg (s, t) hs, hJS])
      (by rw [hcyl.hamiltonianT_eq_of_le_neg (s, t) hs, hHS])
  · simpa only [hJS, hHS] using hev.self_of_nhdsSet y hy (-S, t)

/-- For data truncated outside a neighbourhood of `K₀` and large `R`, exactly one `ξ` in a ball of
`W^{1,q}` that satisfies the constraint at `R` makes `w_R + ξ` a weak solution of the Floer equation
of the truncated data translated by `R`, and it is exponentially small in `R`. -/
private theorem exists_floerData_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add
    (hq : 2 < q) (hqt : q ≠ ∞) (hK₀ : IsCompact K₀) (hJt : ∀ z, ∀ y ∈ K₀, ω.Tames (J z y))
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
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (H' : ℝ × ℝ → V → ℝ),
      (∀ᶠ y in 𝓝ˢ K₀, ∀ z, J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
        H' z =ᶠ[𝓝 y] H z) ∧
      ∃ C r κ : ℝ, 0 < r ∧ 0 < κ ∧ ∀ᶠ R in atTop, ∃ ξ : CylinderSobolev.W1p V q,
        pointConstraint q (zu - (R, 0)) lu ξ = 0 ∧ ‖ξ‖ ≤ C * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
          ∀ η : CylinderSobolev.W1p V q, pointConstraint q (zu - (R, 0)) lu η = 0 → ‖η‖ ≤ r →
            ((∀ᵐ z ∂stripMeasure,
              fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
                  J' (z - (R, 0)) (preglue x u v R z + continuousValue q η z)
                    (fderiv ℝ (preglue x u v R) z (0, 1) +
                      ((η : Lp (V × V × V) q stripMeasure) z).2.2) +
                ω.floerZerothOrder J' (fun _ _ ↦ 0) H' (z - (R, 0))
                  (preglue x u v R z + continuousValue q η z) = 0) ↔ η = ξ) := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨⟨E, hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  have hvK := mem_of_mem_floerCylinderSet hvE
  -- `memLp_jet_fderiv_apply_one_zero` asks for a finite-dimensional kernel.
  have : FiniteDimensional ℝ (ω.floerSobolevOperator q
    (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ Hm w.2) u).ker := .of_finrank_eq_succ hku
  have hkv := LinearMap.ker_eq_bot.2 hbv.1
  have : FiniteDimensional ℝ (ω.floerSobolevOperator q
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v).ker :=
      hkv ▸ inferInstance
  obtain ⟨Qu, hQu⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional_ker hsu
  obtain ⟨Qv, hQv⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional_ker hbv.2
  have hju := hu.memLp_jet_fderiv_apply_one_zero hq hqt (hHm.of_le (by simp))
    (hcyl.periodic_hamiltonian_neg hHper) (hJm.of_le (by simp))
    (hcyl.periodic_almostComplex_neg hJper) hK₀ (hcyl.tames_almostComplex_neg hJt) hLm hx₀ hnd₀ hx
    hnd (by rw [LinearMap.range_eq_top.2 hsu]; exact isClosed_univ)
  obtain ⟨κ, hκ, C, hue, hdue, hve, hdve⟩ := exists_pos_eventually_norm_sub_le_exp_of_mem
    hcyl hH hHper hJ hJper hLm hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hK₀ hJt hu hv
  obtain ⟨B, hBu, hBv⟩ := exists_forall_norm_fderiv_le_of_mem hcyl hH hHper hJ hK₀ hJt hu hv
  -- Truncate the data outside a neighbourhood of `K₀`.
  obtain ⟨J', H', hJ', hH', hev, ⟨hJ1, hH1⟩, ⟨hJp, hHp⟩, hend, hdu, A, hJC, hJ'K, hJ'L,
    hG'K, hG'L⟩ :=
    exists_truncated_floerData (ω := ω) hcyl hH hHper hJ hJper hK₀
  have hdu' (z : ℝ × ℝ) := hdu _ (hu.mem z) z.2
  have hdv (z : ℝ × ℝ) := hev.self_of_nhdsSet _ (hvK z) z
  have hxX (t : ℝ) := ω.hamiltonianVectorField_congr_of_eventuallyEq
    (hdu _ (hu.right_mem hK₀.isClosed t) t).2
  simp only [← hxX] at hdue hdve
  rw [← ω.floerSobolevOperator_congr_data_of_eventuallyEq q u (fun z ↦ (hdu' z).1) (fun _ ↦ .rfl)
    fun z ↦ (hdu' z).2] at hQu hku
  rw [← ω.floerSobolevOperator_congr_data_of_eventuallyEq q v (fun z ↦ (hdv z).1) (fun _ ↦ .rfl)
    fun z ↦ (hdv z).2] at hQv hkv
  obtain ⟨C', r, hr, hξ⟩ :=
    ω.exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_comp_sub hq hqt
      (J := fun t ↦ J' (-S, t)) (H := fun t ↦ H' (-S, t)) (Jv := J') (Ksv := fun _ _ ↦ 0)
      (Ktv := H') hJ1 hH1 hJp hHp (fun t ↦ hxX t ▸ hx t) hu.right_periodic (hu.contDiff_nat 3)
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
      (ContinuousLinearMap.ext hQu) (ContinuousLinearMap.ext hQv) hku hkv hlu
  exact ⟨J', H', hev, C', r, κ, hr, hκ, hξ⟩

/-- **Solutions near the pre-glued maps.** For large `R`, exactly one `ξ` in a ball of `W^{1,q}`
that satisfies the constraint at `R` makes `w_R + ξ` a weak solution of the Floer equation of the
data translated by `R`, and it is exponentially small in `R`. -/
private theorem exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_of_mem
    (hq : 2 < q) (hqt : q ≠ ∞) (hK₀ : IsCompact K₀) (hJt : ∀ z, ∀ y ∈ K₀, ω.Tames (J z y))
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
    ∃ C r κ : ℝ, 0 < r ∧ 0 < κ ∧ ∀ᶠ R in atTop, ∃ ξ : CylinderSobolev.W1p V q,
      pointConstraint q (zu - (R, 0)) lu ξ = 0 ∧ ‖ξ‖ ≤ C * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ η : CylinderSobolev.W1p V q, pointConstraint q (zu - (R, 0)) lu η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
              (J (z - (R, 0)) (preglue x u v R z + continuousValue q η z)
                ).toLinearMap.toContinuousLinearMap
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H (z - (R, 0)))
                    (preglue x u v R z + continuousValue q η z)) = 0) ↔ η = ξ) := by
  obtain ⟨⟨E, hvE⟩, hvm, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨J', H', hev, C, r₁, κ, hr₁, hκ, hξ⟩ :=
    exists_floerData_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add hcyl hH hHper hJ
      hJper hLm hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hq hqt hK₀ hJt hu hv hsu hku hbv hlu
  -- Near the pre-glued maps the truncated data and the original ones give the same equation.
  obtain ⟨r₂, hr₂, hU⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK₀ hu.mem
    (mem_of_mem_floerCylinderSet hvE) hu.tendstoUniformly_atTop hvm hev q
  refine ⟨C, min r₁ r₂, κ, lt_min hr₁ hr₂, hκ, ?_⟩
  filter_upwards [hξ, hU, (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ).eventually
    (ge_mem_nhds (lt_min hr₁ hr₂))] with R ⟨ξ, h0, hξe, _, h⟩ hRU hR
  refine ⟨ξ, h0, hξe, hξe.trans hR, fun η hη hηr ↦ Iff.trans (eventually_congr (.of_forall fun z ↦
    ?_)) (h η hη (hηr.trans (min_le_left _ _)))⟩
  obtain ⟨hJz, hHz⟩ := hRU η (hηr.trans (min_le_right _ _)) z (z - (R, 0))
  rw [floerZerothOrder_def, ω.hamiltonianVectorField_congr_of_eventuallyEq hHz, hJz.eq_of_nhds,
    map_sub, hamiltonianVectorField_const]
  simp [sub_eq_add_neg, add_assoc]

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
  have hsub := subset_of_mem_nhdsSet hK₀K
  obtain ⟨⟨E, hvE⟩, hvm, hvp⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨C, r₁, κ, hr₁, hκ, hξ⟩ :=
    exists_eventually_exists_pointConstraint_eq_zero_ae_floer_preglue_add_of_mem hcyl hH hHper hJ
      hJper hLm hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hq hqt hK₀ (fun z y hy ↦ hJt z y (hsub hy)) hu hv hsu
      hku hbv hlu
  obtain ⟨r₂, hr₂, hU⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK₀ hu.mem
    (mem_of_mem_floerCylinderSet hvE) hu.tendstoUniformly_atTop hvm hK₀K q
  obtain ⟨ξ, hξ⟩ := Filter.skolem.1 hξ
  have hC := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    (hξ.and (hU.and (hC.eventually (ge_mem_nhds (lt_min hr₁ hr₂)))))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, R₀, ξ, squeeze_zero_norm' (hξ.mono fun R hR ↦ hR.2.1) hC,
    fun R hR ↦ ?_⟩
  obtain ⟨⟨h0, hξe, -, h⟩, hRU, hRC⟩ := hR₀ R (le_of_lt hR)
  refine ⟨h0, hξe.trans hRC, fun η hη hηr ↦ ?_⟩
  have hv' : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H K x x₁ :=
    mem_connectingCylinderSet.2 ⟨⟨E, floerCylinderSet_mono hsub le_rfl hvE⟩, hvm, hvp⟩
  rw [preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_iff_ae_floer hcyl hH hHper hJ
    hJper hK hJt hx (hu.mono hsub) hv' hq hqt hx₀ hx₁ (hRU η (hηr.trans (min_le_right _ _)))]
  exact h η hη (hηr.trans (min_le_left _ _))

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
  have hw := (contDiff_uncurry_preglue_of_mem hcyl hH hJ hx hu hv).continuous
  let G : ℝ → C(ℝ × ℝ, V) := fun R ↦
    ⟨fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)),
      ((hw.comp (Continuous.prodMk_right R)).add (continuousValue q (ξ R)).continuous).comp
        (continuous_add_const _)⟩
  have hG (R : ℝ) (z : ℝ × ℝ) :
      G R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)) := rfl
  have hGv : TendstoLocallyUniformly (fun R ↦ ⇑(G R)) v atTop :=
    tendstoLocallyUniformly_preglue_add_continuousValue_add hξ0
  refine ⟨R₀, G, continuousOn_of_forall_mem_connectingCylinderSet_iff hcyl hH hHper hJ hK hJt hx
    (hu.mono hsub) hv' hq hqt hx₀ hx₁ hξ hG,
    fun R hR ↦ mem_connectingCylinderSpace.2 (((hξ R hR).2.2 _ (hξ R hR).1 (hξ R hR).2.1).2 rfl),
    ?_, hGv, fun C hCs hC ↦ ?_⟩
  · refine (tendstoLocallyUniformly_preglue_add_continuousValue_sub (x := x) (v := v) hξ0).congr
      fun R z ↦ ?_
    rw [hG, show z - (2 * R, 0) + (R, 0) = z - (R, 0) by ext <;> simp; ring]
  · -- A limit point of the family in `C` would be `v`, which starts at `x` and not at `x₀`.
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

end Family

end TauCeti.SymplecticForm
