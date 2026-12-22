/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# Orientation transport along the capped exchange family

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}`, whose input end at `1` carries `H_1` and whose
output end, recentred at `c`, carries `H_∞`. Let `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)`
be the realization of the linearized Floer operator of Floer data on `ℂ ∖ {1}`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`TauCeti.Floer.cappedCylindricalWeight`). When `D_u` is Fredholm it has a determinant line
`det (ker D_u) ⊗ (det (coker D_u))^*`, and orienting the moduli spaces of the capped family, hence
counting them with signs, starts from orientations of these lines. They must be compared for
different choices of the data over the core of the capped surface.

Fix a reference datum `(J, K_c)` satisfying the hypotheses of the semi-Fredholm theorems of the
capped family (`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation`),
and a compact subset `K` of `ℂ ∖ {1}`, which may contain the capped puncture `0`. Along a path
`μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of Floer data agreeing with `(J, K_c)` off `K`, `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point along `u`, and
compatible with `ω` along `u`, the operators `D_u` depend continuously on `μ`, so orientations of
their determinant lines are transported along the path (`TauCeti.detLineOrientationTransport`).
This file proves, in the namespace `TauCeti.SymplecticForm`, that the transport depends only on
the endpoints of the path
(`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr`): for two such
paths on `[[a, b]]`, agreeing at `a` and at `b`, the transports from `a` to `b` along the two paths
agree, once the determinant lines of the equal operators at `a` and at `b` are identified. In
particular transport around a loop of data is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_eq_map`), so the
determinant lines are orientable over every loop of data agreeing with `(J, K_c)` off `K`, and the
orientation of one determinant line that transport assigns to an orientation of another does not
depend on the path of such data joining them. This is the capped-surface counterpart of the
statements for the pair of pants (in the namespace `TauCeti.SymplecticForm`,
`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`) and for the PSS plane
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr`).

The proof joins the two paths by a homotopy of data relative to the endpoints. At `(σ, μ)` its
almost complex structures run along the path of Cayley coordinates, relative to a structure
compatible with `ω`, from those of the first path at `μ` to those of the second
(`TauCeti.Floer.pathAlmostComplex`), and its Hamiltonians along the segment between them
(`TauCeti.Floer.pathHamiltonian`). Off `K` both paths are `(J, K_c)`, hence so is every member of
the homotopy, and along `u` its structures stay compatible with `ω`. So every member is Fredholm
exactly when the reference is, by the invariance of the Fredholm property under a change of the
data over a compact set
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data`); the
coefficient fields of the members are essentially bounded
(`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_cappedExchange_data`), agree off `K` and
are jointly continuous over `K`, so the members depend continuously on `(σ, μ)`
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_family`). Orientation
transport is invariant under such a homotopy
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

The moduli spaces of the capped family vary the map as well as the data, so orientations must also
be transported along paths of maps. Let `d_i` be families of maps, jointly `C³` in `(μ, z)` and
vanishing on `ℂ ∖ {1}` off `K`, and consider the paths of maps `μ ↦ u + d_i(μ, ·)`, which need not
solve the Floer equation over `K`. Transport along paths of data and maps with the same data and
the same maps at the endpoints again depends only on the endpoints
(`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_congr`), and
transport around a loop of data and maps is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_eq_map`).
Moving the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_moved`): the operator along
`u + d(μ, ·)` is that along `u` of the data read at the target point moved by `d(μ, z)`, with `K_t`
corrected by `-ω(∂t d(μ, z), ·)`. Off `K` the map `d(μ, ·)` vanishes on an open set, so there the
moved data are the original data, which are `(J, K_c)`; over `K` they are as regular and as
compatible along `u` as the original data along `u + d(μ, ·)`, because `d` is `C³`. So the two
paths of operators are paths of operators along `u` for moved paths of data agreeing with
`(J, K_c)` off `K`, and transport along paths of operators which agree on the interval of
transport agrees (`TauCeti.detLineOrientationTransport_comp_map_eq_of_eqOn`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr`: orientation
  transport of the determinant lines of the operator of the capped family along a path of data
  agreeing with `(J, K_c)` off a compact set depends only on the data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_eq_map`: orientation
  transport around a loop of such data is trivial.
* `detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_congr`:
  orientation transport along a path of such data and of maps `u + d(μ, ·)`, with `d(μ, ·)`
  vanishing off the compact set, depends only on the data and the maps at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_eq_map`:
  orientation transport around a loop of such data and maps is trivial.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The homotopy between two paths of core data of the capped family.** Under the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr`, the operators of
the homotopy `(σ, μ) ↦ (pathAlmostComplex (σ, (μ, ·)), pathHamiltonian (σ, (μ, ·)))` from the first
path (`σ = 0`) to the second (`σ = 1`) depend continuously on `(σ, μ)` over `[[0, 1]] ×ˢ [[a, b]]`,
and they are Fredholm there. -/
private theorem continuousOn_and_isFredholm_cappedExchange_homotopy (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hJt : ∀ z y, ω.Tames (J z y))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {K : Set (ℝ × ℝ)} {a b : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ₁ : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs₁ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt₁ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJJ₂ : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs₂ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt₂ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs₁' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z))
    (hJc₁ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J₁ (μ, z) (u z)))
    (hJc₂ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J₂ (μ, z) (u z)))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u).IsFredholm)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u) (uIcc 0 1 ×ˢ uIcc a b) ∧
    ∀ p ∈ uIcc (0 : ℝ) 1 ×ˢ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u).IsFredholm := by
  -- Off `K` every member of the homotopy is the reference `(J, K_c)`.
  have hoff (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) :=
    And.intro (eqOn_pathAlmostComplex_of_eqOn (hJt₁ := hJt₁) (hJt₂ := hJt₂) h₀ (hJJ₁ p.2 hp)
      (hJJ₂ p.2 hp) p.1) (And.intro (eqOn_pathHamiltonian_of_eqOn (hKs₁ p.2 hp) (hKs₂ p.2 hp) p.1)
        (eqOn_pathHamiltonian_of_eqOn (hKt₁ p.2 hp) (hKt₂ p.2 hp) p.1))
  -- Along `u` the homotopy, hence each member, is `C¹` (`C²` Hamiltonians) in `(σ, μ, z, y)`.
  have hJH (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ)
      (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    contDiffAt_pathAlmostComplex_comp_prodAssoc (μ := p.1) h₀ hJt₁ hJt₂ (hJ₁ p.2 hp z hz)
      (hJ₂ p.2 hp z hz)
  have hKsH (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ)
      (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKs₁' p.2 hp z hz) (hKs₂' p.2 hp z hz)
  have hKtH (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ)
      (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKt₁' p.2 hp z hz) (hKt₂' p.2 hp z hz)
  -- Each member is Fredholm exactly when the reference is.
  have hiff (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) :=
    ω.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data hH hHs hL hc₀ hc₁ hX hx
      hnd hJe hJex hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hK hKU (hoff p hp).1
      (hoff p hp).2.1 (hoff p hp).2.2 hJt (fun z y ↦ tames_pathAlmostComplex h₀ (p.1, (p.2, z)) y)
      (fun z hz ↦ (hJH p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ compatible_pathAlmostComplex h₀ (p := (p.1, (p.2, z))) (hJc₁ p.2 hp z hz)
        (hJc₂ p.2 hp z hz)) (fun z hz ↦ (hKsH p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKtH p hp z hz).comp_prodMap_prodMk_right)
  -- The operators of the homotopy depend continuously on `(σ, μ)`.
  refine ⟨ω.continuousOn_floerConformalSobolevOperator_family
      isWeight_cappedCylindricalWeight.isOpen.measurableSet hK (s := uIcc 0 1 ×ˢ uIcc a b)
      (J := fun q y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (q.1.1, (q.1.2, q.2)) y).toLinearMap.toContinuousLinearMap)
      (fun p hp z hz ↦ hJH p hp.2 z (hKU hz)) (fun p hp z hz ↦ hKsH p hp.2 z (hKU hz))
      (fun p hp z hz ↦ hKtH p hp.2 z (hKU hz)) (fun z hz ↦ hu z (hKU hz))
      (fun z hz ↦ isWeight_cappedCylindricalWeight.continuousOn.continuousAt
        (isWeight_cappedCylindricalWeight.isOpen.mem_nhds (hKU hz)))
      (fun z hz ↦ isWeight_cappedCylindricalWeight.pos z (hKU hz))
      (fun p hp p' hp' z hz hzK ↦ ?_) fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  -- Off `K` the members do not depend on the parameter.
  · exact ⟨by simp only [← (hoff p hp.2).1 ⟨hz, hzK⟩, ← (hoff p' hp'.2).1 ⟨hz, hzK⟩],
      ((hoff p hp.2).2.1 ⟨hz, hzK⟩).symm.trans ((hoff p' hp'.2).2.1 ⟨hz, hzK⟩),
      ((hoff p hp.2).2.2 ⟨hz, hzK⟩).symm.trans ((hoff p' hp'.2).2.2 ⟨hz, hzK⟩)⟩
  -- The coefficient field of each member is essentially bounded.
  · exact ω.memLp_floerConformalJetCoeff_of_cappedExchange_data hH hHs hL hc₀ hc₁
      (fun q hq ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn)
      hJe hJeq hJeq_inf hu hF hF_inf hux hux_inf hδ hδ_inf hK hKU (hoff p hp.2).1 (hoff p hp.2).2.1
      (hoff p hp.2).2.2 (fun z hz ↦ (hJH p hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKsH p hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKtH p hp.2 z hz).comp_prodMap_prodMk_right)
  -- The member at `σ = 0` is the first path at `μ`, which is Fredholm.
  · exact (hiff p hp.2).2 ((hiff (0, p.2) hp.2).1 (by
      simpa only [pathAlmostComplex_zero, pathHamiltonian_zero] using hFr₁ p.2 hp.2))

/-- **Orientation transport along the capped exchange family depends only on the endpoints of the
path of core data.** Let `(J, K_c)` satisfy the hypotheses of the semi-Fredholm theorems of the
member `c ∈ [0, 1]` of the input-exchange family capped at `0` on `ℂ ∖ {1}`
(`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation`), with `J` tame,
`C¹` and compatible with `ω` along `u`: far out on the input end at `1` and on the output end
recentred at `c`, `J` is a `C¹` family `J_q(t)` compatible along the nondegenerate limit orbits
`x_q`, and `u` solves the Floer equation there and converges to the `x_q`. Let `K` be a compact
subset of `ℂ ∖ {1}`.

Let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data on `ℂ ∖ {1}` with
`ω`-tame almost complex structures such that for `μ ∈ [[a, b]]` the data agree with `(J, K_c)` off
`K`, are `C¹` (with `C²` Hamiltonians) jointly in the parameter, the domain point and the target
point along the graph of `u`, and are compatible with `ω` along `u`. Suppose the two paths have
the same data at `μ = a` and at `μ = b`, and that their operators `D_u` are continuous in `μ` and
Fredholm on `[[a, b]]`, as orientation transport requires. Then transporting an orientation of the
determinant line of `D_u` for the data at `a` to `b` along the first path, and along the second
path, gives the same orientation of the determinant line of `D_u` for the data at `b`, once the
determinant lines of the equal operators of the two paths at `a` and at `b` are identified by
`LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hJt : ∀ z y, ω.Tames (J z y))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {K : Set (ℝ × ℝ)} {a b : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ₁ : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs₁ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt₁ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJJ₂ : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs₂ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt₂ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs₁' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z))
    (hJc₁ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J₁ (μ, z) (u z)))
    (hJc₂ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J₂ (μ, z) (u z)))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hJb : ∀ w, J₁ (b, w) = J₂ (b, w))
    (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w)) (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u)) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u)) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  funext o
  -- The homotopy from the first path (`σ = 0`) to the second (`σ = 1`), in Cayley coordinates
  -- relative to a structure compatible with `ω`.
  obtain ⟨J₀, h₀⟩ := ω.exists_compatible
  obtain ⟨hHc, hHF⟩ := continuousOn_and_isFredholm_cappedExchange_homotopy ω hH hHs hL hc₀ hc₁ hX
    hx hnd hJe hJex hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hJt hK hKU hJJ₁ hKs₁
    hKt₁ hJJ₂ hKs₂ hKt₂ hJt₁ hJt₂ hJ₁ hJ₂ hKs₁' hKt₁' hKs₂' hKt₂' hJc₁ hJc₂ hFr₁ h₀
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1) hHc hHF ?_ ?_ ?_ ?_
    hT₁ hFr₁ hT₂ hFr₂ _ _ o
  · exact fun μ ↦ by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [pathAlmostComplex_one, pathHamiltonian_one]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
      pathHamiltonian_of_eq _ (hKsa _), pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
      pathHamiltonian_of_eq _ (hKsb _), pathHamiltonian_of_eq _ (hKtb _)]


/-- **Orientation transport around a loop of core data of the capped exchange family is
trivial.** Under the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr` on a single path
`μ ↦ (J'_μ, K'_{s,μ}, K'_{t,μ})` of data agreeing with `(J, K_c)` off a compact subset of
`ℂ ∖ {1}`, with the same data at `μ = a` and at `μ = b`, transporting an orientation of the
determinant line of `D_u` from `a` to `b` along the path is the identification of the determinant
lines of the equal operators at `a` and at `b`. So the determinant lines of the operator of the
capped family are orientable over every loop of such data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_eq_map
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hJt : ∀ z y, ω.Tames (J z y))
    {J' : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × (ℝ × ℝ) → V → ℝ}
    {K : Set (ℝ × ℝ)} {a b : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J' (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks' (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt' (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt' : ∀ p y, ω.Tames (J' p y))
    (hJ' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks') ((μ, z), u z))
    (hKt' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt') ((μ, z), u z))
    (hJc' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J' (μ, z) (u z)))
    (hJab : ∀ w, J' (a, w) = J' (b, w)) (hKsab : ∀ w, Ks' (a, w) = Ks' (b, w))
    (hKtab : ∀ w, Kt' (a, w) = Kt' (b, w))
    (hT : ContinuousOn (fun μ ↦ (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) u)) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data at `a`, along which transport is the
  -- identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
          cappedCylindricalWeight
          (fun z y ↦ (J' (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks' (a, (μ, z).2)) (fun z ↦ Kt' (a, (μ, z).2)) u =
        ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
          cappedCylindricalWeight (fun z y ↦ (J' (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks' (a, z)) (fun z ↦ Kt' (a, z)) u := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  -- The constant path's data at `(μ, z)` are the data at `(a, z)` composed with the map `g` of
  -- `hg`; the ascriptions elaborate each composite before matching it.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr ω hH
    hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hJt
    (J₂ := fun p ↦ J' (a, p.2)) (Ks₂ := fun p ↦ Ks' (a, p.2)) (Kt₂ := fun p ↦ Kt' (a, p.2)) hK hKU
    hJJ' hKs hKt (fun _ _ ↦ hJJ' a ha) (fun _ _ ↦ hKs a ha) (fun _ _ ↦ hKt a ha) hJt'
    (fun p ↦ hJt' (a, p.2)) hJ'
    (fun μ _ z hz ↦ ((hJ' a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :)) hKs' hKt'
    (fun μ _ z hz ↦ ((hKs' a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦ ((hKt' a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    hJc' (fun _ _ ↦ hJc' a ha) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT _ _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

/-! ### Paths of data and maps -/

/-- **Moving the maps of a path of capped data is moving its data.** Let
`μ ↦ (J'_μ, K_{s,μ}, K_{t,μ})` be a path of Floer data on `ℂ ∖ {1}` agreeing with the reference
`(J, K_c)` off a compact subset `K`, and `d` a family of maps, jointly `C³`, with every `d(μ, ·)`
vanishing on `ℂ ∖ {1}` off `K`. Along `u`, the data read at the target point moved by `d(μ, z)`,
with `K_t` corrected by `-ω(∂t d(μ, z), ·)`, have the operators of the original data along
`u + d(μ, ·)` (`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_moved`). Since
`d(μ, ·)` vanishes on the open set `(ℂ ∖ {1}) \ K`, the moved data still agree with `(J, K_c)` off
`K`, and they are as regular and as compatible along `u` as the original data along
`u + d(μ, ·)`: these are the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr` on the moved path,
except tameness, which is that of the original structures at the moved target point. -/
private theorem cappedExchange_moved (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    {L c : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {J' : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {K : Set (ℝ × ℝ)} {I : Set ℝ} (hK : IsCompact K)
    (hJJ : ∀ μ ∈ I,
      EqOn J (fun z ↦ J' (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs : ∀ μ ∈ I,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt : ∀ μ ∈ I,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hd : ∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 d (μ, z))
    (hd₀ : ∀ μ ∈ I,
      EqOn (fun z ↦ d (μ, z)) 0 ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJ' : ∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs' : ∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt' : ∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hJc : ∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J' (μ, z) (u z + d (μ, z))))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z) :
    (∀ μ ∈ I, EqOn J (fun z ↦ movedAlmostComplex J' d (μ, z))
      ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K)) ∧
    (∀ μ ∈ I,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ movedHamiltonian Ks d (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K)) ∧
    (∀ μ ∈ I,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ ω.movedTimeHamiltonian Kt d (μ, z))
        ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K)) ∧
    (∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦
        (movedAlmostComplex J' d p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry (movedHamiltonian Ks d)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry (ω.movedTimeHamiltonian Kt d)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (movedAlmostComplex J' d (μ, z) (u z))) ∧
    (∀ μ ∈ I, ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) (fun w ↦ u w + d (μ, w)) =
      ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight
        (fun z y ↦ (movedAlmostComplex J' d (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ movedHamiltonian Ks d (μ, z)) (fun z ↦ ω.movedTimeHamiltonian Kt d (μ, z)) u) := by
  -- `ℂ ∖ {1}` minus the compact set `K` is open, so off `K` the map `d(μ, ·)` vanishes near `z`,
  -- with its derivative, and there the moved data are the original data.
  have hopen : IsOpen ({z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 1} \ K) :=
    isWeight_cappedCylindricalWeight.isOpen.sdiff hK.isClosed
  have hev (μ : ℝ) (hμ : μ ∈ I) {z : ℝ × ℝ}
      (hz : z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 1} \ K) :
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 z] 0 :=
    eventuallyEq_of_mem (hopen.mem_nhds hz) (hd₀ μ hμ)
  refine ⟨fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_,
    fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ ↦ ?_⟩
  · exact (hJJ μ hμ hz).trans (movedAlmostComplex_eq_of_eq_zero J' (hev μ hμ hz).eq_of_nhds).symm
  · exact (hKs μ hμ hz).trans (movedHamiltonian_eq_of_eq_zero Ks (hev μ hμ hz).eq_of_nhds).symm
  · exact (hKt μ hμ hz).trans (ω.movedTimeHamiltonian_eq_of_eventuallyEq_zero Kt (hev μ hμ hz)).symm
  · exact contDiffAt_movedAlmostComplex (hJ' μ hμ z hz) ((hd μ hμ z hz).of_le (by norm_num))
  · exact contDiffAt_movedHamiltonian (hKs' μ hμ z hz) ((hd μ hμ z hz).of_le (by norm_num))
  · exact ω.contDiffAt_movedTimeHamiltonian (hKt' μ hμ z hz) ((hd μ hμ z hz).of_le (by norm_num))
  · rw [movedAlmostComplex_apply]
    exact hJc μ hμ z hz
  · -- Along `u + d(μ, ·)` the operator is that of the moved data along `u`.
    exact ω.floerConformalSobolevOperator_fun_add_eq_moved
      isWeight_cappedCylindricalWeight.isOpen.measurableSet _ _ _ μ
      (fun z hz ↦ (hu z hz).differentiableAt one_ne_zero)
      (fun z hz ↦ ((hd μ hμ z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)) fun z hz ↦ (((hKt' μ hμ z hz).comp (u z + d (μ, z))
          (contDiffAt_const.prodMk contDiffAt_id)).eventually (by simp)).mono
            fun y hy ↦ hy.differentiableAt (by norm_num)

/-- **Orientation transport along the capped exchange family depends only on the endpoints of the
path of core data and maps.** Let `(J, K_c)`, `u`, the orbits `x_q` and the compact subset `K` of
`ℂ ∖ {1}` be as in `detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr`,
and let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data on `ℂ ∖ {1}`
with `ω`-tame almost complex structures agreeing with `(J, K_c)` off `K` for `μ ∈ [[a, b]]`. Let
`d_i` be two families of maps, jointly `C³` in `(μ, z)` on `[[a, b]] × (ℂ ∖ {1})`, with every
`d_i(μ, ·)` vanishing on `ℂ ∖ {1}` off `K`, and consider the paths of maps `u + d_i(μ, ·)`, which
need not solve the Floer equation over `K`. Suppose that along them the data are `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point, and compatible
with `ω`, that the two paths have the same data and the same maps at `μ = a` and at `μ = b`, and
that the operators `D_{u + d_i(μ, ·)}` of the paths are continuous in `μ` and Fredholm on
`[[a, b]]`. Then transporting an orientation of the determinant line of the operator at `a` to `b`
along the first path, and along the second path, gives the same orientation of the determinant
line of the operator at `b`, once the determinant lines of the equal operators of the two paths
at `a` and at `b` are identified by `LinearMap.detLineCongrOfEq`.

Moving the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_moved`): along `u + d(μ, ·)` the
operator is that along `u` of the data read at the target point moved by `d(μ, z)`, with `K_t`
corrected by `-ω(∂t d(μ, z), ·)`. These moved data agree with `(J, K_c)` off `K`, so this is the
statement along `u` for the two moved paths of data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_congr
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hJt : ∀ z y, ω.Tames (J z y))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {d₁ d₂ : ℝ × (ℝ × ℝ) → V} {K : Set (ℝ × ℝ)}
    {a b : ℝ} (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ₁ : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs₁ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt₁ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt₁ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJJ₂ : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs₂ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt₂ : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt₂ (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hd₁ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 d₁ (μ, z))
    (hd₂ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 d₂ (μ, z))
    (hd₁₀ : ∀ μ ∈ uIcc a b,
      EqOn (fun z ↦ d₁ (μ, z)) 0 ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hd₂₀ : ∀ μ ∈ uIcc a b,
      EqOn (fun z ↦ d₂ (μ, z)) 0 ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₁ (μ, z)))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₂ (μ, z)))
    (hKs₁' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z + d₁ (μ, z)))
    (hKt₁' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z + d₁ (μ, z)))
    (hKs₂' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z + d₂ (μ, z)))
    (hKt₂' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z + d₂ (μ, z)))
    (hJc₁ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J₁ (μ, z) (u z + d₁ (μ, z))))
    (hJc₂ : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J₂ (μ, z) (u z + d₂ (μ, z))))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hda : ∀ w, d₁ (a, w) = d₂ (a, w))
    (hJb : ∀ w, J₁ (b, w) = J₂ (b, w)) (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w))
    (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w)) (hdb : ∀ w, d₁ (b, w) = d₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  obtain ⟨hJJ₁', hKs₁'', hKt₁'', hJ₁', hKs₁''', hKt₁''', hJc₁', heq₁⟩ :=
    cappedExchange_moved ω hK hJJ₁ hKs₁ hKt₁ hd₁ hd₁₀ hJ₁ hKs₁' hKt₁' hJc₁ hu
  obtain ⟨hJJ₂', hKs₂'', hKt₂'', hJ₂', hKs₂''', hKt₂''', hJc₂', heq₂⟩ :=
    cappedExchange_moved ω hK hJJ₂ hKs₂ hKt₂ hd₂ hd₂₀ hJ₂ hKs₂' hKt₂' hJc₂ hu
  -- Along `u`, transport along the two moved paths of data agrees.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_congr ω hH
    hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hJt
    hK hKU hJJ₁' hKs₁'' hKt₁'' hJJ₂' hKs₂'' hKt₂''
    (fun p y ↦ by rw [movedAlmostComplex_apply]; exact hJt₁ p _)
    (fun p y ↦ by rw [movedAlmostComplex_apply]; exact hJt₂ p _) hJ₁' hJ₂' hKs₁''' hKt₁'''
    hKs₂''' hKt₂''' hJc₁' hJc₂'
    (fun w ↦ funext fun y ↦ by simp only [movedAlmostComplex_apply, hJa, hda])
    (fun w ↦ funext fun y ↦ by simp only [movedHamiltonian_apply, hKsa, hda])
    (fun w ↦ funext fun y ↦ by simp only [movedTimeHamiltonian_apply, hKta, hda])
    (fun w ↦ funext fun y ↦ by simp only [movedAlmostComplex_apply, hJb, hdb])
    (fun w ↦ funext fun y ↦ by simp only [movedHamiltonian_apply, hKsb, hdb])
    (fun w ↦ funext fun y ↦ by simp only [movedTimeHamiltonian_apply, hKtb, hdb])
    (hT₁.congr fun μ hμ ↦ (heq₁ μ hμ).symm) (fun μ hμ ↦ heq₁ μ hμ ▸ hFr₁ μ hμ)
    (hT₂.congr fun μ hμ ↦ (heq₂ μ hμ).symm) (fun μ hμ ↦ heq₂ μ hμ ▸ hFr₂ μ hμ)
  -- Transport along each path of maps is transport along its moved path of data.
  exact detLineOrientationTransport_comp_map_eq_of_eqOn heq₁ heq₂ hT₁ hFr₁ hT₂ hFr₂ _ _ key

/-- **Orientation transport around a loop of core data and maps of the capped exchange family is
trivial.** Under the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_congr` on a
single path `μ ↦ (J'_μ, K'_{s,μ}, K'_{t,μ})` of data agreeing with `(J, K_c)` off a compact subset
`K` of `ℂ ∖ {1}` and a single path of maps `μ ↦ u + d(μ, ·)` with every `d(μ, ·)` vanishing off
`K`, with the same data and the same map at `μ = a` and at `μ = b`, transporting an orientation of
the determinant line of the operator at `a` to `b` along the path is the identification of the
determinant lines of the equal operators at `a` and at `b`. So the determinant lines of the
operator of the capped family are orientable over every loop of such data and maps. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_eq_map
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    (hJt : ∀ z y, ω.Tames (J z y))
    {J' : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × (ℝ × ℝ) → V → ℝ}
    {d : ℝ × (ℝ × ℝ) → V} {K : Set (ℝ × ℝ)} {a b : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : ∀ μ ∈ uIcc a b,
      EqOn J (fun z ↦ J' (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z ↦ Ks' (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt : ∀ μ ∈ uIcc a b,
      EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) (fun z ↦ Kt' (μ, z)) ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hd : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 d (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a b,
      EqOn (fun z ↦ d (μ, z)) 0 ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt' : ∀ p y, ω.Tames (J' p y))
    (hJ' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Ks') ((μ, z), u z + d (μ, z)))
    (hKt' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 2 (uncurry Kt') ((μ, z), u z + d (μ, z)))
    (hJc' : ∀ μ ∈ uIcc a b, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J' (μ, z) (u z + d (μ, z))))
    (hJab : ∀ w, J' (a, w) = J' (b, w)) (hKsab : ∀ w, Ks' (a, w) = Ks' (b, w))
    (hKtab : ∀ w, Kt' (a, w) = Kt' (b, w)) (hdab : ∀ w, d (a, w) = d (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab, hdab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data and the map at `a`, along which
  -- transport is the identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
          cappedCylindricalWeight
          (fun z y ↦ (J' (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks' (a, (μ, z).2)) (fun z ↦ Kt' (a, (μ, z).2)) (fun w ↦ u w + d (a, (μ, w).2)) =
        ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
          cappedCylindricalWeight (fun z y ↦ (J' (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks' (a, z)) (fun z ↦ Kt' (a, z)) fun w ↦ u w + d (a, w) := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : ℝ × (ℝ × ℝ) ↦ (a, p.2) := contDiff_const.prodMk contDiff_snd
  have hg' : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  -- The constant path's data and map at `(μ, z)` are those at `(a, z)` composed with the maps `g`
  -- of `hg` and `hg'`; the empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its own
  -- first, and the result then matches the required map because `Function.comp` unfolds
  -- definitionally.
  have key :=
    detLineOrientationTransport_floerConformalSobolevOperator_cappedExchange_fun_add_congr ω hH
    hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hJt
    (J₂ := fun p ↦ J' (a, p.2)) (Ks₂ := fun p ↦ Ks' (a, p.2)) (Kt₂ := fun p ↦ Kt' (a, p.2))
    (d₂ := fun p ↦ d (a, p.2)) hK hKU hJJ' hKs hKt (fun _ _ ↦ hJJ' a ha) (fun _ _ ↦ hKs a ha)
    (fun _ _ ↦ hKt a ha) hd
    (fun μ _ z hz ↦ ((hd a ha z hz).comp (μ, z) (hg.of_le le_top).contDiffAt :)) hd₀
    (fun _ _ ↦ hd₀ a ha) hJt' (fun p ↦ hJt' (a, p.2)) hJ'
    (fun μ _ z hz ↦
      ((hJ' a ha z hz).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :)) hKs' hKt'
    (fun μ _ z hz ↦
      ((hKs' a ha z hz).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦
      ((hKt' a ha z hz).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    hJc' (fun _ _ ↦ hJc' a ha) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm)
    (fun w ↦ (hdab w).symm) hT hFr (continuousOn_const.congr fun μ _ ↦ hconst μ)
    (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT hFr _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

end TauCeti.SymplecticForm
