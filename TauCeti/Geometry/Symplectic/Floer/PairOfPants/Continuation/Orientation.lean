/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Orientation

/-!
# Orientation transport along pairs of pants with moving continuation necks

Pair-of-pants products for two choices of end Hamiltonians are compared by gluing continuation
cylinders to the ends of the pair of pants `S = ℂ ∖ {0, 1}`. The datum of this gluing,
`TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, is the pair-of-pants datum of the inner
Hamiltonians `G` on the pants side of necks placed at the positions `L_q`, a continuation datum from
`G_q` to `H_q` along each neck, and `H_q(t) dt` beyond it. Moving the neck positions along a path
`μ ↦ L(μ)` gives the one-parameter families of pairs of pants whose broken ends are the two
compositions of continuation maps with pair-of-pants products. Orienting the moduli spaces of these
families, hence counting their boundaries with signs, starts from orientations of the determinant
lines `det (ker D_u) ⊗ (det (coker D_u))^*` of the realizations
`D_u : W^{1,2}_0(S, V) → L²(S, V)` (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the
cylindrical weight) of the linearized Floer operators of the members, transported along the path.

These families satisfy the hypotheses of the orientation transport theorems for the pair-of-pants
operator along paths of data with fixed end data, and so inherit them. Near every parameter, and
over a compact interval of parameters, the neck positions are bounded, so beyond a single height
`2 + max_μ ∑_q |L_q(μ)|` every member is the pair-of-pants datum of the outer Hamiltonians `H`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_components_eq`); and for neck positions which
are `C²` in the parameter the data are `C²` jointly in the parameter, the domain point and the
target point (`TauCeti.Floer.contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp`). Hence,
in the namespace `TauCeti.SymplecticForm`:

* the operators `D_u` of the data with neck positions `L(p)` and almost complex structures `J_p`
  depend continuously on the parameter `p`
  (`continuousOn_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_family`), which
  is the continuity that orientation transport along the path requires; on a complex inner product
  space with `ω = Im ⟪·, ·⟫`, for `C³` outer Hamiltonians, one-periodic orbits `x_q` and
  structures `t ↦ J_q(t, x_q(t))` of class `C²` along them, they are Fredholm by
  `isFredholm_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation`;
* orientation transport of the determinant lines of these operators along a path of neck positions
  and almost complex structures depends only on the data at the endpoints
  (`detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_congr`), and
  transport around a loop is trivial
  (`detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_eq_map`);
* the same holds along paths of neck positions, almost complex structures and maps
  `μ ↦ u + d(μ, ·)`, with `d` jointly `C³` and vanishing far out on the ends
  (`detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_fun_add_congr`,
  `detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_fun_add_eq_map`).

So the orientation of the determinant line at one neck position that transport assigns to an
orientation at another does not depend on how the necks, the almost complex structures over the
core or the maps are moved in between, as long as the end data stay fixed.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

/-- If the neck positions `L p` satisfy `∑_q |L_q(p)| ≤ Λ` for every parameter `p ∈ s`, there is
a height `R ≥ R₁` beyond which, on every end, the components of every datum with continuation
necks at the positions `L p` are those of the pair-of-pants datum of the outer Hamiltonians. -/
private theorem exists_le_forall_pairOfPantsContinuationPerturbation_components_eq_of_le
    {M : Type*} {G H : Puncture → ℝ → M → ℝ} {P : Type*} {s : Set P} {L : P → Puncture → ℝ}
    {Λ : ℝ} (hΛ : ∀ p ∈ s, ∑ r, |L p r| ≤ Λ) (R₁ : ℝ) :
    ∃ R, R₁ ≤ R ∧ ∀ p ∈ s, ∀ q, ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord q z).1 →
      (fun x ↦ pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z)
          x 1) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        (fun x ↦ pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z)
          x Complex.I) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I :=
  ⟨max R₁ (2 + Λ), le_max_left _ _, fun p hp q _ hz ↦
    pairOfPantsContinuationPerturbation_components_eq
      ((add_le_add_right (hΛ p hp) 2).trans (le_max_right _ _)) q hz⟩

/-- On a compact set `s` of parameters along which the neck positions `L p` are continuous, there
is a height `R ≥ R₁` beyond which, on every end, the components of every datum with continuation
necks at the positions `L p` are those of the pair-of-pants datum of the outer Hamiltonians. -/
private theorem exists_le_forall_pairOfPantsContinuationPerturbation_components_eq
    {M : Type*} {G H : Puncture → ℝ → M → ℝ} {P : Type*} [TopologicalSpace P] {s : Set P}
    (hs : IsCompact s) {L : P → Puncture → ℝ} (hL : ContinuousOn L s) (R₁ : ℝ) :
    ∃ R, R₁ ≤ R ∧ ∀ p ∈ s, ∀ q, ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord q z).1 →
      (fun x ↦ pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z)
          x 1) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        (fun x ↦ pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z)
          x Complex.I) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
  obtain ⟨Λ, hΛ⟩ := hs.bddAbove_image (f := fun p ↦ ∑ r, |L p r|)
    (continuousOn_finsetSum _ fun r _ ↦ ((continuous_apply r).comp_continuousOn hL).abs)
  exact exists_le_forall_pairOfPantsContinuationPerturbation_components_eq_of_le
    (fun p hp ↦ hΛ (mem_image_of_mem _ hp)) R₁

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Continuity of the operators along a family of continuation necks.** Let `G_q` and `H_q` be
jointly `C²` period-one inner and outer Hamiltonians on the three ends of `S = ℂ ∖ {0, 1}`, on a
finite-dimensional symplectic inner product space `(V, ω)`, and let `L p` be neck positions
depending on a parameter `p` of a set `s` of a normed space, `C²` at every point of `s`. Let
`J_p` be almost complex structures on `S`, `C¹` jointly in the parameter, the domain point and the
target point along the graph of a map `u` which is `C¹` on `S`, and equal to `C¹` families
`J_q(t)` beyond the height `R₁` of every end. Suppose that beyond `R₁` the map `u` solves the Floer
equation of every member, its loops in each end chart converging uniformly to a loop `x_q`,
continuous on `[0, 1]`, with slice defects tending uniformly to zero. Then the realizations
`D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the data
`(J_p, TauCeti.Floer.pairOfPantsContinuationPerturbation G H (L p))` depend continuously on
`p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_family
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q, ContinuousOn (x q) (Icc 0 1)) {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {L : P → Puncture → ℝ} (hL : ∀ p ∈ s, ContDiffAt ℝ 2 L p)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je q ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun r : (P × (ℝ × ℝ)) × V ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p, z) (u z)) (ω.perturbedFDeriv
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L p) (Complex.equivRealProdCLM.symm z) x
          Complex.I) u) s := by
  intro p hp
  -- Near `p` the neck positions are bounded, so beyond a single height every member of the family
  -- over the part `t` of `s` near `p` is the pair-of-pants datum of `H`.
  have hc : ContinuousAt (fun p' ↦ ∑ r, |L p' r|) p :=
    tendsto_finsetSum _ fun r _ ↦
      ((continuous_apply r).continuousAt.comp (hL p hp).continuousAt).abs
  set t := s ∩ {p' | ∑ r, |L p' r| < ∑ r, |L p r| + 1}
  have ht : t ∈ 𝓝[s] p := inter_mem_nhdsWithin s (hc.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨R, hR₁, hK⟩ := exists_le_forall_pairOfPantsContinuationPerturbation_components_eq_of_le
    (G := G) (H := H) (s := t) (fun p' hp' ↦ hp'.2.le) R₁
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ ht
  refine ω.continuousOn_floerConformalSobolevOperator_pairOfPants_family (H := fun _ ↦ H)
    (fun _ _ ↦ hH) (fun q ↦ (hHs q).comp contDiff_snd) hx hJe (s := t)
    (Ks := fun r x ↦
      pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x 1)
    (Kt := fun r x ↦
      pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x
        Complex.I)
    (fun p' hp' q ζ hζ ↦ hJeq p' hp'.1 q ζ (hR₁.trans hζ)) (fun p' hp' q z _ hz ↦ hK p' hp' q z hz)
    (fun p' hp' ↦ hJ p' hp'.1)
    (fun p' hp' z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL p' hp'.1) hz (u z) 1)
    (fun p' hp' z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL p' hp'.1) hz (u z) Complex.I) hu
    (fun p' hp' q z hz hzR ↦ hF p' hp'.1 q z hz (hR₁.trans hzR)) hux (fun _ _ ↦ hδ) p
    ⟨hp, by simp only [Set.mem_ofPred_eq, lt_add_one]⟩

/-! ### Paths of neck positions and almost complex structures -/

/-- **Orientation transport along moving continuation necks depends only on the endpoints.** Let
`G_q` and `H_q` be jointly `C²` period-one inner and outer Hamiltonians on the three ends of
`S = ℂ ∖ {0, 1}`, on a finite-dimensional symplectic inner product space `(V, ω)`, and `J_q(t)` a
`C¹` family of almost complex structures for each end `q`. Let `u` be a `C¹` map on `S` whose loops
in each end chart converge uniformly to a nondegenerate one-periodic orbit `x_q` of the end-chart
Hamiltonian `H'_q(t, x) = ±H_q(±t, x)` of the outer Hamiltonians, along which `J_q` is compatible
with `ω`, with slice defects tending uniformly to zero.

Let `μ ↦ (J_{i,μ}, L_i(μ))`, `i = 1, 2`, be two paths of `ω`-tame almost complex structures on `S`
and neck positions, with the data `(J_{i,μ}, TauCeti.Floer.pairOfPantsContinuationPerturbation G H
(L_i(μ)))`. Suppose that for `μ ∈ [[a, b]]` the neck positions are `C²` in `μ`, the structures are
`C¹` jointly in the parameter, the domain point and the target point along the graph of `u`,
compatible with `ω` along `u`, and equal to `J_q(t)` beyond the height `R_i` of every end, where
`u` solves the Floer equation of each path. Suppose the two paths have the same structures and
neck positions at `μ = a` and at `μ = b`, and that their operators `D_u` are Fredholm on
`[[a, b]]`, as orientation transport requires; on a complex inner product space with
`ω = Im ⟪·, ·⟫`, for `C³` outer Hamiltonians, one-periodic orbits `x_q` and structures
`t ↦ J_q(t, x_q(t))` of class `C²`, this holds by
`isFredholm_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation`. The operators are
continuous in `μ` by
`continuousOn_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_family`, which
supplies the continuity that orientation transport also requires. Then transporting an orientation
of the determinant line of `D_u` for the data at `a` to `b` along the first path, and along the
second path, gives the same orientation of the determinant line of `D_u` for the data at `b`, once
the determinant lines of the equal operators of the two paths at `a` and at `b` are identified by
`LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_congr
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {C : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (C q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {L₁ L₂ : ℝ → Puncture → ℝ}
    {R₁ R₂ : ℝ} {u : ℝ × ℝ → V} {a b : ℝ}
    (hL₁ : ∀ μ ∈ uIcc a b, ContDiffAt ℝ 2 L₁ μ) (hL₂ : ∀ μ ∈ uIcc a b, ContDiffAt ℝ 2 L₂ μ)
    (hJeq₁ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 →
      J₁ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₂ ≤ ζ.1 →
      J₂ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J₁ (μ, z) (u z)))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J₂ (μ, z) (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF₁ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ (μ, z) (u z)) (ω.perturbedFDeriv
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF₂ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₂ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₂ (μ, z) (u z)) (ω.perturbedFDeriv
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hLa : L₁ a = L₂ a) (hJb : ∀ w, J₁ (b, w) = J₂ (b, w))
    (hLb : L₁ b = L₂ b)
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm)
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm) :
    detLineOrientationTransport a b
        (ω.continuousOn_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_family hG
          hH hGs hHs (fun q ↦ continuousOn_of_forall_continuousAt fun t _ ↦ (hx q t).continuousAt)
          hJe hL₂ hJeq₂ hJ₂ hu hF₂ hux hδ) hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hLa])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hLb])) ∘
        detLineOrientationTransport a b
          (ω.continuousOn_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_family
            hG hH hGs hHs
            (fun q ↦ continuousOn_of_forall_continuousAt fun t _ ↦ (hx q t).continuousAt)
            hJe hL₁ hJeq₁ hJ₁ hu hF₁ hux hδ) hFr₁ := by
  -- Beyond a single height every member of either path is the pair-of-pants datum of `H`.
  obtain ⟨R₁', hR₁, hK₁⟩ := exists_le_forall_pairOfPantsContinuationPerturbation_components_eq
    (G := G) (H := H) isCompact_uIcc (fun μ hμ ↦ (hL₁ μ hμ).continuousAt.continuousWithinAt) R₁
  obtain ⟨R₂', hR₂, hK₂⟩ := exists_le_forall_pairOfPantsContinuationPerturbation_components_eq
    (G := G) (H := H) isCompact_uIcc (fun μ hμ ↦ (hL₂ μ hμ).continuousAt.continuousWithinAt) R₂
  exact detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr ω hH hHs hX hx
    hnd hJe hJex
    (Ks₁ := fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₁ r.1) (Complex.equivRealProdCLM.symm r.2) x 1)
    (Kt₁ := fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₁ r.1) (Complex.equivRealProdCLM.symm r.2) x
        Complex.I)
    (Ks₂ := fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₂ r.1) (Complex.equivRealProdCLM.symm r.2) x 1)
    (Kt₂ := fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₂ r.1) (Complex.equivRealProdCLM.symm r.2) x
        Complex.I)
    (fun μ hμ q ζ hζ ↦ hJeq₁ μ hμ q ζ (hR₁.trans hζ))
    (fun μ hμ q ζ hζ ↦ hJeq₂ μ hμ q ζ (hR₂.trans hζ))
    (fun μ hμ q z _ hz ↦ hK₁ μ hμ q z hz) (fun μ hμ q z _ hz ↦ hK₂ μ hμ q z hz) hJ₁ hJ₂
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₁ μ hμ) hz (u z) 1)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₁ μ hμ) hz (u z) Complex.I)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₂ μ hμ) hz (u z) 1)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₂ μ hμ) hz (u z) Complex.I)
    hJt₁ hJt₂ hc₁ hc₂ hu (fun μ hμ q z hz hzR ↦ hF₁ μ hμ q z hz (hR₁.trans hzR)) hux hδ hJa
    (fun _ ↦ by simp only [hLa]) (fun _ ↦ by simp only [hLa]) hJb (fun _ ↦ by simp only [hLb])
    (fun _ ↦ by simp only [hLb]) _ hFr₁ _ hFr₂

/-- **Orientation transport around a loop of continuation necks is trivial.** Under the hypotheses
of `detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_congr` on a single
path `μ ↦ (J_μ, L(μ))` of almost complex structures and neck positions, with the same structures and
neck positions at `μ = a` and at `μ = b`, transporting an orientation of the determinant line of
`D_u` from `a` to `b` along the path is the identification of the determinant lines of the equal
operators at `a` and at `b`. So the determinant lines are orientable over every loop of neck
positions and almost complex structures with fixed end data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_eq_map
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {C : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (C q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {L : ℝ → Puncture → ℝ} {R₁ : ℝ}
    {u : ℝ × ℝ → V} {a b : ℝ} (hL : ∀ μ ∈ uIcc a b, ContDiffAt ℝ 2 L μ)
    (hJeq : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z)) (ω.perturbedFDeriv
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJab : ∀ w, J (a, w) = J (b, w)) (hLab : L a = L b)
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a b
        (ω.continuousOn_floerConformalSobolevOperator_pairOfPantsContinuationPerturbation_family hG
          hH hGs hHs (fun q ↦ continuousOn_of_forall_continuousAt fun t _ ↦ (hx q t).continuousAt)
          hJe hL hJeq hJ hu hF hux hδ) hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hLab])) o := by
  obtain ⟨R, hR₁, hK⟩ := exists_le_forall_pairOfPantsContinuationPerturbation_components_eq
    (G := G) (H := H) isCompact_uIcc (fun μ hμ ↦ (hL μ hμ).continuousAt.continuousWithinAt) R₁
  exact detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_eq_map ω hH hHs hX hx
    hnd hJe hJex
    (Ks := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x 1))
    (Kt := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x
        Complex.I))
    (fun μ hμ q ζ hζ ↦ hJeq μ hμ q ζ (hR₁.trans hζ)) (fun μ hμ q z _ hz ↦ hK μ hμ q z hz) hJ
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL μ hμ) hz (u z) 1)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL μ hμ) hz (u z) Complex.I)
    hJt hc hu (fun μ hμ q z hz hzR ↦ hF μ hμ q z hz (hR₁.trans hzR)) hux hδ hJab
    (fun _ ↦ by simp only [hLab]) (fun _ ↦ by simp only [hLab]) _ hFr

/-! ### Paths of neck positions, almost complex structures and maps -/

/-- **Orientation transport along moving continuation necks and maps depends only on the
endpoints.** Under the hypotheses on the end data of
`detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_congr`, let
`μ ↦ (J_{i,μ}, L_i(μ))`, `i = 1, 2`, be two paths of `ω`-tame almost complex structures on
`S = ℂ ∖ {0, 1}` and neck positions, `C²` in `μ`, with the structures equal to `J_q(t)` beyond the
height `R_i` of every end, where `u` solves the Floer equation of the first path. Let `d_i` be two
families of maps, jointly `C³` in `(μ, z)` on `[[a, b]] × S`, with every `d_i(μ, ·)` vanishing
beyond the height `R₀` of every end, and consider the paths of maps `u + d_i(μ, ·)`, which need not
solve the Floer equation over the core. Suppose that along them the structures are `C¹` jointly in
the parameter, the domain point and the target point, and compatible with `ω`, that the two paths
have the same structures, neck positions and maps at `μ = a` and at `μ = b`, and that the operators
`D_{u + d_i(μ, ·)}` of the paths are continuous in `μ` and Fredholm on `[[a, b]]`. Then
transporting an orientation of the determinant line of the operator at `a` to `b` along the first
path, and along the second path, gives the same orientation of the determinant line of the
operator at `b`, once the determinant lines of the equal operators of the two paths at `a` and at
`b` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_fun_add_congr
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {C : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (C q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {L₁ L₂ : ℝ → Puncture → ℝ}
    {R₁ R₂ : ℝ} {u : ℝ × ℝ → V} {d₁ d₂ : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ}
    (hL₁ : ∀ μ ∈ uIcc a b, ContDiffAt ℝ 2 L₁ μ) (hL₂ : ∀ μ ∈ uIcc a b, ContDiffAt ℝ 2 L₂ μ)
    (hJeq₁ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 →
      J₁ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₂ ≤ ζ.1 →
      J₂ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hd₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 d₁ (μ, z))
    (hd₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 d₂ (μ, z))
    (hd₁₀ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      R₀ ≤ (positiveEndCoord q z).1 → d₁ (μ, z) = 0)
    (hd₂₀ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      R₀ ≤ (positiveEndCoord q z).1 → d₂ (μ, z) = 0)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₁ (μ, z)))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₂ (μ, z)))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ω.Compatible (J₁ (μ, z) (u z + d₁ (μ, z))))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ω.Compatible (J₂ (μ, z) (u z + d₂ (μ, z))))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF₁ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ (μ, z) (u z)) (ω.perturbedFDeriv
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hLa : L₁ a = L₂ a) (hda : ∀ w, d₁ (a, w) = d₂ (a, w))
    (hJb : ∀ w, J₁ (b, w) = J₂ (b, w)) (hLb : L₁ b = L₂ b) (hdb : ∀ w, d₁ (b, w) = d₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) fun w ↦ u w + d₁ (μ, w)) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₁ μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) fun w ↦ u w + d₂ (μ, w)) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L₂ μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hLa, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hLb, hdb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  -- Beyond a single height every member of either path is the pair-of-pants datum of `H`.
  obtain ⟨R₁', hR₁, hK₁⟩ := exists_le_forall_pairOfPantsContinuationPerturbation_components_eq
    (G := G) (H := H) isCompact_uIcc (fun μ hμ ↦ (hL₁ μ hμ).continuousAt.continuousWithinAt) R₁
  obtain ⟨R₂', hR₂, hK₂⟩ := exists_le_forall_pairOfPantsContinuationPerturbation_components_eq
    (G := G) (H := H) isCompact_uIcc (fun μ hμ ↦ (hL₂ μ hμ).continuousAt.continuousWithinAt) R₂
  exact detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_fun_add_congr ω hH
    hHs hX hx hnd hJe hJex
    (Ks₁ := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₁ r.1) (Complex.equivRealProdCLM.symm r.2) x 1))
    (Kt₁ := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₁ r.1) (Complex.equivRealProdCLM.symm r.2) x
        Complex.I))
    (Ks₂ := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₂ r.1) (Complex.equivRealProdCLM.symm r.2) x 1))
    (Kt₂ := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L₂ r.1) (Complex.equivRealProdCLM.symm r.2) x
        Complex.I))
    (fun μ hμ q ζ hζ ↦ hJeq₁ μ hμ q ζ (hR₁.trans hζ))
    (fun μ hμ q ζ hζ ↦ hJeq₂ μ hμ q ζ (hR₂.trans hζ))
    (fun μ hμ q z _ hz ↦ hK₁ μ hμ q z hz) (fun μ hμ q z _ hz ↦ hK₂ μ hμ q z hz) hd₁ hd₂ hd₁₀ hd₂₀
    hJ₁ hJ₂
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₁ μ hμ) hz (u z + d₁ (μ, z)) 1)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₁ μ hμ) hz (u z + d₁ (μ, z)) Complex.I)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₂ μ hμ) hz (u z + d₂ (μ, z)) 1)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL₂ μ hμ) hz (u z + d₂ (μ, z)) Complex.I)
    hJt₁ hJt₂ hc₁ hc₂ hu (fun μ hμ q z hz hzR ↦ hF₁ μ hμ q z hz (hR₁.trans hzR)) hux hδ hJa
    (fun _ ↦ by simp only [hLa]) (fun _ ↦ by simp only [hLa]) hda hJb (fun _ ↦ by simp only [hLb])
    (fun _ ↦ by simp only [hLb]) hdb hT₁ hFr₁ hT₂ hFr₂

/-- **Orientation transport around a loop of continuation necks and maps is trivial.** Under the
hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_fun_add_congr` on a
single path of almost complex structures and neck positions `μ ↦ (J_μ, L(μ))` and maps
`μ ↦ u + d(μ, ·)`, with the same structures, neck positions and map at `μ = a` and at `μ = b`,
transporting an orientation of the determinant line of the operator at `a` to `b` along the path is
the identification of the determinant lines of the equal operators at `a` and at `b`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_continuationNecks_fun_add_eq_map
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {C : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (C q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {L : ℝ → Puncture → ℝ} {R₁ : ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ}
    (hL : ∀ μ ∈ uIcc a b, ContDiffAt ℝ 2 L μ)
    (hJeq : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hd : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 d (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      R₀ ≤ (positiveEndCoord q z).1 → d (μ, z) = 0)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ω.Compatible (J (μ, z) (u z + d (μ, z))))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z)) (ω.perturbedFDeriv
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJab : ∀ w, J (a, w) = J (b, w)) (hLab : L a = L b) (hdab : ∀ w, d (a, w) = d (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦
        pairOfPantsContinuationPerturbation G H (L μ) (Complex.equivRealProdCLM.symm z) x
          Complex.I) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hLab, hdab])) o := by
  obtain ⟨R, hR₁, hK⟩ := exists_le_forall_pairOfPantsContinuationPerturbation_components_eq
    (G := G) (H := H) isCompact_uIcc (fun μ hμ ↦ (hL μ hμ).continuousAt.continuousWithinAt) R₁
  exact detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_fun_add_eq_map ω hH
    hHs hX hx hnd hJe hJex
    (Ks := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x 1))
    (Kt := (fun r x ↦
      pairOfPantsContinuationPerturbation G H (L r.1) (Complex.equivRealProdCLM.symm r.2) x
        Complex.I))
    (fun μ hμ q ζ hζ ↦ hJeq μ hμ q ζ (hR₁.trans hζ)) (fun μ hμ q z _ hz ↦ hK μ hμ q z hz) hd hd₀
    hJ
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL μ hμ) hz (u z + d (μ, z)) 1)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation_comp hG hH hGs hHs
      (hL μ hμ) hz (u z + d (μ, z)) Complex.I)
    hJt hc hu (fun μ hμ q z hz hzR ↦ hF μ hμ q z hz (hR₁.trans hzR)) hux hδ hJab
    (fun _ ↦ by simp only [hLab]) (fun _ ↦ by simp only [hLab]) hdab hT hFr

end TauCeti.SymplecticForm
