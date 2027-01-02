/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
public import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing

/-!
# Gluing a Floer trajectory to a rigid solution of a family of continuation data

Let `(V, ω)` be a finite-dimensional symplectic vector space and let `(J_p, H_p)` be homotopies of
Floer data from `(H₋, J₋)` to `(H₊, J₊)`, smooth in the parameter `p` in an open subset `O` of a
finite-dimensional space `P`, with ends independent of `p`. A solution of the family is a pair
`(p, v)` of a parameter and a continuation cylinder for the data at `p`. Consider a once-broken
solution: a nonstationary connecting trajectory `u` of `(H₋, J₋)` from `x₀` to `x` and a solution
`(p₀, v)` from the orbit `x` of `H₋` to the orbit `x₁` of `H₊`. Suppose that both are regular and
rigid: the linearized operator `D_u` is onto with one-dimensional kernel, and the linearization
`(ξ, μ) ↦ D_v ξ + S μ` of the equation of the family at `(p₀, v)` is bijective, where `S` is the
parameter derivative `TauCeti.SymplecticForm.floerParameterDeriv`. So `D_v` itself is injective of
index `-dim P`, and for `P ≠ 0` the cylinder `v` is not a regular solution for the data at `p₀`.
This file shows that the broken solution is the limit of a continuous one-parameter family of
solutions `(p_R, G_R)` from `x₀` to `x₁`.

* **Existence and uniqueness**, proved in
  `TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing`, where the case of a single datum is
  derived from it. Let `w_R = TauCeti.Floer.preglue x u v R` be the pre-glued maps. Fix
  a point `zu` and a functional `lu` with `lu (∂_s u zu) ≠ 0`. For large `R` exactly one pair
  `(ξ_R, p_R)` in a small ball around `(0, p₀)` in `W^{1,q}(ℝ × S¹, V) × P` with
  `lu (ξ_R (zu - (R, 0))) = 0` gives a continuation cylinder `G_R = (w_R + ξ_R)(s + R, t)` for the
  data at `p_R`, and `(ξ_R, p_R) → (0, p₀)` as `R → ∞`
  (`TauCeti.SymplecticForm.exists_tendsto_forall_mem_connectingCylinderSet_family_iff`).
* **Continuity.** The solutions `(p_R, G_R)` depend continuously on `R`
  (`TauCeti.SymplecticForm.continuousOn_of_forall_mem_connectingCylinderSet_family_iff`). They
  converge to `(p₀, v)`, and the translates of `G_R` by `-2 R` to `u` (`TauCeti.SymplecticForm.`
  `exists_continuousOn_tendstoLocallyUniformly_of_forall_mem_connectingCylinderSet_family_iff`).
* **Breaking.** The family `(p_R, G_R)` breaks into the once-broken solution, in the sense of the
  filter `TauCeti.SymplecticForm.cylinderFamilyBreakingFilter`
  (`TauCeti.SymplecticForm.exists_continuous_tendsto_cylinderFamilyBreakingFilter_inl`), so this
  filter is nontrivial (`TauCeti.SymplecticForm.neBot_cylinderFamilyBreakingFilter_inl`).

For `P = ℝ` the rigid solutions of a path of homotopies count the chain homotopy between two
continuation maps, and the chain homotopy equation is read off from the ends of the one-dimensional
spaces of solutions of the path. The solutions glued here form a continuous ray that approaches the
broken solution, and for each fixed `R` the solution is unique under the point constraint. That the
ray is an entire end, so that every solution near the broken one lies on it, is not proved here. The
broken solutions considered here break at the negative end, and the parameter `p₀` is an interior
point of the set of parameters.

For a family consisting of one datum, `P = 0`, these are the results of
`TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing`. In general the equation for the data at `p`
is the one for the data at `p₀` with the further term of
`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_ae_eq_floer_sub`. The data depend on the parameter
only over a compact part `|s| ≤ s₀` of the cylinder, since they are cylindrical near the ends with a
radius independent of `p`. There, after translation by `R`, the pre-glued map `w_R` is equal to `v`
for large `R`, so that the further term along `w_R` is the translate of one map, the further term
along `v`. Translation is an isometry of the Sobolev spaces, so the norm of its linearization and
the bound on the error of the linearization are uniform in `R`. The continuity and the convergence
are proved as for one datum, from
`TauCeti.SymplecticForm.exists_norm_le_pointConstraint_eq_zero_of_tendstoLocallyUniformly` and
`TauCeti.SymplecticForm.exists_continuousMap_tendstoLocallyUniformly_preglue_add_continuousValue`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11, on the
  ends of the spaces of solutions of a homotopy of homotopies.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure measurePreserving_add_strip)

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {S : ℝ} {K K₀ : Set V}
  {O : Set P} {p₀ : P} {u₀ u v : ℝ × ℝ → V} {x₀ x x₁ : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable (hO : IsOpen O) (hp₀ : p₀ ∈ O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp S u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))

section Continuity

variable [FiniteDimensional ℝ P] (hK : IsCompact K) (hJt : ∀ p ∈ O, ∀ z y, ω.Tames (J p z y))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hu : ω.IsConnectingTrajectory Hm Jm K x₀ x u)
  (hv : v ∈ ω.connectingCylinderSet (J p₀) (fun _ _ ↦ 0) (H p₀) K x x₁)
  (hq : 2 < q) (hqt : q ≠ ∞) {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} {r R₀ : ℝ}
  (hr : Metric.closedBall p₀ r ⊆ O) {y : ℝ → CylinderSobolev.W1p V q × P}
  (hy : ∀ R > R₀, pointConstraint q (zu - (R, 0)) lu (y R).1 = 0 ∧ ‖y R - (0, p₀)‖ ≤ r ∧
    ∀ η : CylinderSobolev.W1p V q × P, pointConstraint q (zu - (R, 0)) lu η.1 = 0 →
      ‖η - (0, p₀)‖ ≤ r →
      ((fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η.1 (z + (R, 0))) ∈
        ω.connectingCylinderSet (J η.2) (fun _ _ ↦ 0) (H η.2) K x₀ x₁ ↔ η = y R))
include hO hp₀ hcyl hH hJ hHper hK hJt hx₀ hx hx₁ hu hv hq hqt hr hy

/-- **Continuity of the glued solutions in the gluing parameter.** Let `(J_p, H_p)`, `p ∈ O`, be a
family of homotopies of Floer data as in
`TauCeti.SymplecticForm.exists_tendsto_forall_mem_connectingCylinderSet_family_iff`, with `J_p`
tamed by `ω` everywhere, let `u` be a connecting trajectory of `(H₋, J₋)` from `x₀` to `x` and `v` a
continuation cylinder for the data at `p₀` from `x` to `x₁`, between orbits, both in the compact set
`K`, and let `2 < q < ∞`. Suppose that, for `R > R₀`, the pair `(ξ_R, p_R)` is the only `(η, p)` in
a fixed ball around `(0, p₀)` whose parameters lie in `O` that satisfies the point constraint at `R`
and for which `(w_R + η)(s + R, t)` is a continuation cylinder in `K` from `x₀` to `x₁` for the data
at `p`. Then the parameters `p_R` and the glued cylinders `G_R = (w_R + ξ_R)(s + R, t)` depend
continuously on `R > R₀`, the cylinders in the compact-open topology. -/
theorem continuousOn_of_forall_mem_connectingCylinderSet_family_iff {G : ℝ → C(ℝ × ℝ, V)}
    (hG : ∀ R > R₀, ∀ z,
      G R z = preglue x u v R (z + (R, 0)) + continuousValue q (y R).1 (z + (R, 0))) :
    ContinuousOn (fun R ↦ ((y R).2, G R)) (Ioi R₀) := by
  have hH₀ := hH.contDiff_slice hp₀
  have hJ₀ := hJ.contDiff_slice hp₀
  have hJtK : ∀ p ∈ O, ∀ z, ∀ y ∈ K, ω.Tames (J p z y) := fun p hp z y _ ↦ hJt p hp z y
  have hmem {R : ℝ} (hR : R > R₀) :
      ⇑(G R) ∈ ω.connectingCylinderSet (J (y R).2) (fun _ _ ↦ 0) (H (y R).2) K x₀ x₁ :=
    funext (hG R hR) ▸ ((hy R hR).2.2 _ (hy R hR).1 (hy R hR).2.1).2 rfl
  have hball {R : ℝ} (hR : R > R₀) : (y R).2 ∈ Metric.closedBall p₀ r :=
    mem_closedBall_iff_norm.2 ((norm_snd_le (y R - (0, p₀))).trans (hy R hR).2.1)
  have hC := isCompact_closedBall p₀ r
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_subset_floerCylinderSet hO hC hr
    (fun p hp ↦ hcyl p (hr hp)) hH (fun p hp ↦ hJ.contDiff_slice (hr hp))
    (fun p hp ↦ hHper p (hr hp)) hK (fun p hp ↦ hJtK p (hr hp)) hx₀ hx₁
  intro R' hR'
  refine tendsto_of_subseq_tendsto fun ρ hρ ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_nhdsWithin_iff.1 hρ).2
  -- Along a subsequence the parameters converge to `p'` and the cylinders, with their derivatives,
  -- to a Floer cylinder `f` for the data at `p'`.
  obtain ⟨φ, hφ, p', hp', hpp', f, hf, hlim, hdlim⟩ :=
    exists_subseq_tendstoLocallyUniformly_floerCylinderSet_family (Ks := fun _ _ _ ↦ 0) hO
      contDiffOn_const hH hJ (fun _ _ _ _ ↦ rfl) hHper hK hJt hC hr
      (fun n ↦ hball (hN (n + N) (Nat.le_add_left _ _)))
      (u := fun n ↦ G (ρ (n + N))) fun n ↦ hE _ (hball (hN _ (Nat.le_add_left _ _)))
        (hmem (hN _ (Nat.le_add_left _ _)))
  refine ⟨fun n ↦ φ n + N, ?_⟩
  set a : ℕ → ℝ := fun n ↦ ρ (φ n + N)
  have ha : Tendsto a atTop (𝓝 R') :=
    (tendsto_nhdsWithin_iff.1 hρ).1.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have haR (n : ℕ) : a n > R₀ := hN _ (Nat.le_add_left _ _)
  have hn (n : ℕ) : ‖(y (a n)).1‖ ≤ r := by
    simpa using (norm_fst_le (y (a n) - (0, p₀))).trans (hy _ (haR n)).2.1
  -- By uniqueness `(p', f)` is the solution at `R'`.
  obtain ⟨η, hηr, hη0, rfl⟩ := exists_norm_le_pointConstraint_eq_zero_of_tendstoLocallyUniformly
    (hcyl p₀ hp₀) hH₀ hJ₀ hx hu hv hq hqt ha hn (fun n ↦ (hy _ (haR n)).1)
    (fun n ↦ hG (a n) (haR n))
    (fun n ↦ contDiff_of_mem_floerCylinderSet (hE _ (hball (haR n)) (hmem (haR n))))
    (contDiff_of_mem_floerCylinderSet hf) hlim hdlim
  have hηy : (η, p') = y R' := ((hy R' hR').2.2 (η, p') hη0 (by
    simpa [Prod.norm_def] using ⟨hηr, mem_closedBall_iff_norm.1 hp'⟩)).1
    (preglue_add_continuousValue_comp_add_mem_connectingCylinderSet_of_mem_floerCylinderSet
      (hcyl p₀ hp₀) hH₀ (hHper p₀ hp₀) hJ₀ hK (hJtK p₀ hp₀) hx hu hv hq hqt hf)
  refine Tendsto.prodMk_nhds (hηy ▸ hpp') (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ?_)
  rwa [show η = (y R').1 from congrArg Prod.fst hηy, ← funext (hG R' hR')] at hlim

/-- **The family of glued solutions.** Under the assumptions of
`TauCeti.SymplecticForm.continuousOn_of_forall_mem_connectingCylinderSet_family_iff`, let the pairs
`(ξ_R, p_R)` tend to `(0, p₀)` as `R → ∞`. Then the glued cylinders `G_R = (w_R + ξ_R)(s + R, t)`
are continuous maps, which for `R > R₀` are continuation cylinders in `K` from `x₀` to `x₁` for the
data at `p_R`, and `(p_R, G_R)` depends continuously on `R`. As `R → ∞`, the pairs `(p_R, G_R)`
converge to `(p₀, v)` and the maps `(s, t) ↦ G_R(s - 2 R, t)` to `u`, locally uniformly. -/
theorem exists_continuousOn_tendstoLocallyUniformly_of_forall_mem_connectingCylinderSet_family_iff
    (hy0 : Tendsto y atTop (𝓝 (0, p₀))) :
    ∃ G : ℝ → C(ℝ × ℝ, V),
      (∀ R z, G R z = preglue x u v R (z + (R, 0)) + continuousValue q (y R).1 (z + (R, 0))) ∧
      ContinuousOn (fun R ↦ ((y R).2, G R)) (Ioi R₀) ∧
      (∀ R > R₀, ⇑(G R) ∈
        ω.connectingCylinderSet (J (y R).2) (fun _ _ ↦ 0) (H (y R).2) K x₀ x₁) ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z - (2 * R, 0))) u atTop ∧
      TendstoLocallyUniformly (fun R ↦ ⇑(G R)) v atTop := by
  obtain ⟨G, hG, hGu, hGv⟩ :=
    exists_continuousMap_tendstoLocallyUniformly_preglue_add_continuousValue (hcyl p₀ hp₀)
      (hH.contDiff_slice hp₀) (hJ.contDiff_slice hp₀) hx hu hv (ξ := fun R ↦ (y R).1)
      ((continuous_fst.tendsto _).comp hy0)
  exact ⟨G, hG, continuousOn_of_forall_mem_connectingCylinderSet_family_iff hO hp₀ hcyl hH hJ hHper
      hK hJt hx₀ hx hx₁ hu hv hq hqt hr hy fun R _ ↦ hG R,
    fun R hR ↦ funext (hG R) ▸ ((hy R hR).2.2 _ (hy R hR).1 (hy R hR).2.1).2 rfl, hGu, hGv⟩

end Continuity

section End

variable [FiniteDimensional ℝ P] {C : Set P} {Mm Mp : ℝ≥0}
  {x : ω.periodicOrbitsIn Hm K} {z : ω.periodicOrbitsIn Hp K}
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
  (hK : IsCompact K) (hJt : ∀ p ∈ O, ∀ z y, ω.Tames (J p z y))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndx : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x.val 0))
  (hndz : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (z.val 0))
  (hq : 2 < q) (hqt : q ≠ ∞) (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
  (y : {y : ω.periodicOrbitsIn Hm K // y ≠ x})
  (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1)
    (y.val.val 0))
  (g : ω.connectingTrajectorySpace Hm Jm K x y.val)
  (v : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C K y.val z)
  (hvO : v.val.1 ∈ O) (hvC : C ∈ 𝓝 v.val.1) (hgK₀ : ∀ w, g.val w ∈ K₀)
  (hvK₀ : ∀ w, v.val.2 w ∈ K₀)
  (hsg : Surjective (ω.floerSobolevOperator q
    (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ Hm w.2) g.val))
  (hkg : Module.finrank ℝ (ω.floerSobolevOperator q
    (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ Hm w.2) g.val).ker = 1)
  (hbv : Bijective ((ω.floerSobolevOperator q
    (fun w y ↦ (J v.val.1 w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H v.val.1)
      v.val.2).coprod (applyToLpL (ω.floerParameterDeriv
        (fun p w y ↦ (J p w y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H v.val.2
          v.val.1) q stripMeasure)))
include hO hcyl hH hJ hHper hJper hK hJt hLm hLp hndx hndz hndy hq hqt hK₀ hK₀K hvO hvC hgK₀ hvK₀
  hsg hkg hbv

/-- **A once-broken solution of a family is the limit of a continuous ray of solutions.** Let
`(J_p, H_p)` be homotopies of Floer data on the cylinder, smooth in `(p, z, x)` for `p` in an open
subset `O` of a finite-dimensional space `P`, of period one in `t` and cylindrical near the ends,
with radius and end data independent of `p` and with `J_p` tamed by `ω`. Let the suspended vector
fields of `H₋` and `H₊` be globally Lipschitz, and let `x` and `y ≠ x` be nondegenerate one-periodic
orbits of `H₋`, and `z` one of `H₊`, in the compact set `K`. Let `g` be a connecting trajectory of
`(H₋, J₋)` from `x` to `y`, and `(p₀, v)` a solution of the family from `y` to `z`, with `p₀ ∈ O` in
the interior of the set `C` of parameters, and with values in a compact set `K₀` of which `K` is a
neighbourhood. Suppose that, for some `2 < q < ∞`, the linearized operator `D_g` on
`W^{1,q}(ℝ × S¹, V)` is onto with one-dimensional kernel, and that `(ξ, μ) ↦ D_v ξ + S μ` is
bijective on `W^{1,q}(ℝ × S¹, V) × P`, where `S` is the parameter derivative of the family along
`v`.

Then there is a continuous family of solutions `(p_R, G_R)`, `R > R₀`, over `C` in `K` from `x` to
`z` that breaks into `(g, (p₀, v))` as `R → ∞`. -/
theorem exists_continuous_tendsto_cylinderFamilyBreakingFilter_inl :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C K x z),
      Continuous G ∧ Tendsto G atTop (cylinderFamilyBreakingFilter (Jp := Jp)
        (.inl ⟨y, Quotient.mk _ g, connectingCylinderFamilySpaceEquiv v⟩)) := by
  have hx := periodicOrbitsIn.hasDerivAt x
  have hy := periodicOrbitsIn.hasDerivAt y.val
  have hz := periodicOrbitsIn.hasDerivAt z
  have hg := isConnectingTrajectory_val g
  have hv := mem_connectingCylinderSpace.1 (mem_connectingCylinderFamilySpace.1 v.property).2
  have hv₀ : ⇑v.val.2 ∈
      ω.connectingCylinderSet (J v.val.1) (fun _ _ ↦ 0) (H v.val.1) K₀ y.val z := by
    obtain ⟨⟨E, hE⟩, hlim⟩ := mem_connectingCylinderSet.1 hv
    obtain ⟨h₁, h₂, -, h₃⟩ := mem_floerCylinderSet.1 hE
    exact mem_connectingCylinderSet.2 ⟨⟨E, mem_floerCylinderSet.2 ⟨h₁, h₂, hvK₀, h₃⟩⟩, hlim⟩
  -- Glue along a hyperplane transverse to `g`.
  obtain ⟨zu, hzu⟩ := hg.exists_fderiv_apply_one_zero_ne_zero
    (hg.exists_apply_ne_apply_zero (Subtype.coe_ne_coe.2 y.property.symm))
  obtain ⟨r, -, hr, a, ξ, hξ0, hξ⟩ := exists_tendsto_forall_mem_connectingCylinderSet_family_iff hO
    hvO hcyl hH hJ hHper hJper hLm hLp hx hndx hy hndy hz hndz hq hqt hK₀
    { hg with mem := hgK₀ } hv₀ hsg hkg hbv (zu := zu) (lu := innerSL ℝ (fderiv ℝ g.val zu (1, 0)))
    (by simpa using hzu) hK (fun p hp z y _ ↦ hJt p hp z y) hK₀K
  obtain ⟨G₀, -, hG₀c, hmem, hG₀g, hG₀v⟩ :=
    exists_continuousOn_tendstoLocallyUniformly_of_forall_mem_connectingCylinderSet_family_iff hO
      hvO hcyl hH hJ hHper hK hJt hx hy hz hg hv hq hqt hr hξ hξ0
  have hGg : Tendsto (fun R ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (G₀ R)) atTop
      (𝓝 g.val) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (hG₀g.congr fun R w ↦ by
      rw [translationFlow_apply]
      exact congrArg (G₀ R) (by ext <;> simp [sub_eq_add_neg]))
  -- Far out the parameters lie in `C`.
  have hp : Tendsto (fun R ↦ (ξ R).2) atTop (𝓝 v.val.1) := (continuous_snd.tendsto _).comp hξ0
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hp.eventually hvC)
  have hval : Tendsto (Subtype.val : Ioi (max a b) → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  refine ⟨max a b, fun R ↦ ⟨((ξ R).2, G₀ R), mem_connectingCylinderFamilySpace.2
    ⟨hb R ((le_max_right _ _).trans (le_of_lt R.property)), mem_connectingCylinderSpace.2
      (hmem R ((le_max_left _ _).trans_lt R.property))⟩⟩,
    .subtype_mk (continuousOn_iff_continuous_domRestrict.1
      (hG₀c.mono (Ioi_subset_Ioi (le_max_left _ _)))) _,
    tendsto_cylinderFamilyBreakingFilter_inl y g v
      (tendsto_neg_atTop_atBot.comp (hval.const_mul_atTop two_pos))
      ((hp.prodMk_nhds (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hG₀v)).comp hval)
      (hGg.comp hval)⟩

/-- **The breaking filter of a regular rigid once-broken solution is nontrivial.** Under the
hypotheses of
`TauCeti.SymplecticForm.exists_continuous_tendsto_cylinderFamilyBreakingFilter_inl`, there are
solutions of the family over `C` in `K` from `x` to `z` arbitrarily close to the once-broken
solution `(g, (p₀, v))`. -/
theorem neBot_cylinderFamilyBreakingFilter_inl :
    (cylinderFamilyBreakingFilter (Jp := Jp)
      (.inl ⟨y, Quotient.mk _ g, connectingCylinderFamilySpaceEquiv v⟩) :
        Filter (ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H C K x z)).NeBot := by
  obtain ⟨R₀, G, -, hG⟩ := exists_continuous_tendsto_cylinderFamilyBreakingFilter_inl hO hcyl hH hJ
    hHper hJper hK hJt hLm hLp hndx hndz hq hqt hK₀ hK₀K y hndy g v hvO hvC hgK₀ hvK₀ hsg hkg hbv
  exact hG.neBot

end End

end TauCeti.SymplecticForm
