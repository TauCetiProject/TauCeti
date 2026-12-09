/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.Plane.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path

/-!
# Orientation transport for a PSS plane along paths of data and maps

Let `u` be a finite-energy solution of the Floer equation of the positive PSS plane for a
period-one Hamiltonian `H` on a finite-dimensional symplectic inner product space `(V, ω)`, on the
end `‖w‖ > r` of the plane, asymptotic to nondegenerate one-periodic orbits of `H`. For Floer data
`(J, K_s, K_t)` on the plane that are the data of the PSS plane on the end (the structures a fixed
family `J_q(t)`, the Hamiltonians the perturbation of the positive PSS plane) and whose structures
are compatible with `ω` along `u` on the disc `‖w‖ ≤ r`, the realization
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer operator is Fredholm
(`isFredholm_floerConformalSobolevOperator_of_finite_energy_positive` and
`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`, in the namespace
`TauCeti.SymplecticForm`), so it has a determinant line `det (ker D_u) ⊗ (det (coker D_u))^*`.
Orienting the moduli spaces of PSS planes starts from orientations of these lines, and they must be
compared for different choices of the data over the disc.

Along a path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of such data, jointly `C³` in the parameter along `u`
(with `C²` Hamiltonians), the operators `D_u` depend continuously on `μ` in operator norm
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_family`), so orientations of
their determinant lines are transported along the path (`TauCeti.detLineOrientationTransport`).
This file proves that the transport depends only on the endpoints of the path
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr`):
for two paths of data defined on `[[a, b]]` and agreeing at `a` and at `b`, the transports from `a`
to `b` along the two paths agree, once the determinant lines of the equal operators at `a` and at
`b` are identified. In particular, transport around a loop of data is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_eq_map`, in the namespace
`TauCeti.SymplecticForm`), so the determinant lines of a PSS plane are orientable over every loop
of data with fixed end values.

The proof joins the two paths by a homotopy relative to the endpoints: at `(σ, μ)` it takes the
structure whose Cayley coordinates, relative to a fixed compatible structure, lie at `σ` on the
segment between those of the two paths at `μ` (`TauCeti.Floer.pathAlmostComplex`), and the
Hamiltonians at `σ` on the segment between them (`TauCeti.Floer.pathHamiltonian`). This homotopy is
compatible along `u` on the disc, is the data of the PSS plane on the end, and is `C³` along `u` in
both parameters (with `C²` Hamiltonians), so its operators are Fredholm and depend continuously on
`(σ, μ)`, and orientation transport is invariant under it
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

The moduli spaces of PSS planes vary the map as well as the data, so orientations must also be
transported along paths of maps. Let `d_i` be families of maps, `C³` over the parameter interval
and vanishing on the end there, and consider the paths of maps `μ ↦ u + d_i(μ, ·)`, which need not
solve the Floer equation over the disc. Transport along paths of data and maps with the same data
and the same maps at the endpoints again depends only on the endpoints
(`detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_congr`), and transport
around a loop of data and maps is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_eq_map`). Moving the
map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): the operator
along `u + d(μ, ·)` is that along `u` of the data read at the target point moved by `d(μ, z)`, with
`K_t` corrected by `-ω(∂t d(μ, z), ·)`. These moved data are as regular along `u` as the original
data along `u + d(μ, ·)`, because `d` is `C³`, and they are the data of the PSS plane on the end,
where `d` vanishes. The moved Hamiltonians are in general not those of a PSS
plane over the disc, which is why the statement for paths of data allows any Hamiltonians there.

Every PSS plane is the positive plane for a rescaled Hamiltonian
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the statements cover the negative plane as
well. These are the PSS-plane counterparts of the statements for the pair of pants
(`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr` and
`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_fun_add_congr`, in the
namespace `TauCeti.SymplecticForm`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr`: orientation transport
  of the determinant lines of `D_u` along a path of data with fixed end values depends only on the
  data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_eq_map`: orientation transport
  around a loop of such data is trivial.
* `detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_congr`: orientation
  transport along a path of data and maps with fixed end values depends only on the data and the
  maps at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_eq_map`: orientation
  transport around a loop of data and maps is trivial.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and their Fredholm theory.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The operator of a PSS plane for Floer data `(J, K_s, K_t)` that are the data of the plane on
the end `‖w‖ > r`, `C³` along `u` (with `C²` Hamiltonians) and compatible with `ω` along `u` on the
disc, is Fredholm, with an essentially bounded coefficient field on conformal jets. -/
private theorem isFredholm_and_memLp_of_pssPlane_data (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {r : ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hJr : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hKr : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks z = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hc : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r → ω.Compatible (J z (u z)))
    (hu : ContDiff ℝ 3 u) (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict univ) := by
  have hFJ (z : ℝ × ℝ) (hz : r < ‖Complex.equivRealProdCLM.symm z‖) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V) := by
    rw [hJr z hz]
    exact hF z hz
  exact ⟨(ω.isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation hH hHs
    hL hK hJq hJqper hJqK hJ hJr hu hc huK hFJ hE hnd hKs hKt (fun z hz ↦ (hKr z hz).1)
    (fun z hz ↦ (hKr z hz).2)).1,
    ω.memLp_floerConformalJetCoeff_of_pssPlane_perturbation hH (hHs.of_le (by norm_num)) hL hK hJq
      hJqper (fun t y hy ↦ (hJqK t y hy).tames) (fun z ↦ (hJ z).of_le (by norm_num)) hJr
      (hu.of_le (by norm_num)) hu.contDiffOn huK hFJ hE hnd hKs hKt (fun z hz ↦ (hKr z hz).1)
      (fun z hz ↦ (hKr z hz).2)⟩

/-- The operators of a PSS plane along the homotopy of data between two paths of data with the
end values of the plane are continuous in `(σ, μ)`, and Fredholm where both paths are compatible
with `ω` along `u` on the disc. -/
private theorem continuousOn_and_isFredholm_pssPlane_homotopy
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {r : ℝ} {u : ℝ × ℝ → V} {a b : ℝ}
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hJr₁ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J₁ (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hJr₂ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J₂ (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hKr₁ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks₁ (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₁ (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKr₂ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks₂ (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₂ (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J₁ (μ, z) (u z)))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J₂ (μ, z) (u z)))
    (hu : ContDiff ℝ 3 u) (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u) (uIcc 0 1 ×ˢ uIcc a b) ∧
    ∀ p ∈ uIcc 0 1 ×ˢ uIcc a b, (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u).IsFredholm := by
  -- On the end both paths are the data of the PSS plane, hence so is every member of the
  -- homotopy.
  have hend (σ : ℝ) {μ : ℝ} (hμ : μ ∈ uIcc a b) (z : ℝ × ℝ)
      (hz : r < ‖Complex.equivRealProdCLM.symm z‖) :
      pathAlmostComplex h₀ hJt₁ hJt₂ (σ, (μ, z)) =
        Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im :=
    funext fun y ↦ (pathAlmostComplex_of_eq h₀ σ (congrFun ((hJr₁ μ hμ z hz).trans
      (hJr₂ μ hμ z hz).symm) y)).trans (congrFun (hJr₁ μ hμ z hz) y)
  have hKend (σ : ℝ) {μ : ℝ} (hμ : μ ∈ uIcc a b) (z : ℝ × ℝ)
      (hz : r < ‖Complex.equivRealProdCLM.symm z‖) :
      pathHamiltonian Ks₁ Ks₂ (σ, (μ, z)) =
          (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        pathHamiltonian Kt₁ Kt₂ (σ, (μ, z)) =
          fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I :=
    ⟨(pathHamiltonian_of_eq σ ((hKr₁ μ hμ z hz).1.trans (hKr₂ μ hμ z hz).1.symm)).trans
        (hKr₁ μ hμ z hz).1,
      (pathHamiltonian_of_eq σ ((hKr₁ μ hμ z hz).2.trans (hKr₂ μ hμ z hz).2.symm)).trans
        (hKr₁ μ hμ z hz).2⟩
  -- Over the parameter interval the homotopy is `C³` along `u` in both parameters, with `C²`
  -- Hamiltonians.
  have hJH (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) :=
    contDiffAt_pathAlmostComplex_comp_prodAssoc (μ := p.1) h₀ hJt₁ hJt₂ (hJ₁ p.2 hp z)
      (hJ₂ p.2 hp z)
  have hKsH (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) :=
    contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKs₁ p.2 hp z) (hKs₂ p.2 hp z)
  have hKtH (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) :=
    contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKt₁ p.2 hp z) (hKt₂ p.2 hp z)
  -- Over the parameter rectangle every member is compatible along `u` on the disc.
  have hmem (p : ℝ × ℝ) (hp : p ∈ uIcc 0 1 ×ˢ uIcc a b) :=
    isFredholm_and_memLp_of_pssPlane_data ω hH hHs hL hK hJq hJqper hJqK
      (J := fun z ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)))
      (Ks := fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (Kt := fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z)))
      (fun z ↦ (hJH p hp.2 z).comp_prodMap_prodMk_right)
      (fun z ↦ (hKsH p hp.2 z).comp_prodMap_prodMk_right)
      (fun z ↦ (hKtH p hp.2 z).comp_prodMap_prodMk_right) (hend p.1 hp.2) (hKend p.1 hp.2)
      (fun z hz ↦ compatible_pathAlmostComplex h₀ (p := (p.1, (p.2, z))) (hc₁ p.2 hp.2 z hz)
        (hc₂ p.2 hp.2 z hz)) hu huK hF hE hnd
  -- Off the compact disc the data do not depend on the parameters.
  refine ⟨ω.continuousOn_floerConformalSobolevOperator_family MeasurableSet.univ
      (isCompact_setOf_norm_equivRealProdCLM_symm_le r) (s := uIcc 0 1 ×ˢ uIcc a b)
      (J := fun q y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (q.1.1, (q.1.2, q.2)) y).toLinearMap.toContinuousLinearMap)
      (Ks := fun q ↦ pathHamiltonian Ks₁ Ks₂ (q.1.1, (q.1.2, q.2)))
      (Kt := fun q ↦ pathHamiltonian Kt₁ Kt₂ (q.1.1, (q.1.2, q.2)))
      (fun p hp z _ ↦ (hJH p hp.2 z).of_le (by norm_num)) (fun p hp z _ ↦ hKsH p hp.2 z)
      (fun p hp z _ ↦ hKtH p hp.2 z) (fun z _ ↦ (hu.of_le (by norm_num)).contDiffAt)
      (fun z _ ↦ continuous_cylindricalWeight.continuousAt)
      (fun z _ ↦ isWeight_cylindricalWeight.pos _ (mem_univ z)) (fun p hp p' hp' z _ hz ↦ ?_)
      (fun p hp ↦ (hmem p hp).2), fun p hp ↦ (hmem p hp).1⟩
  have hz' : r < ‖Complex.equivRealProdCLM.symm z‖ := not_le.1 hz
  exact ⟨by simp only [hend p.1 hp.2 z hz', hend p'.1 hp'.2 z hz'],
    (hKend p.1 hp.2 z hz').1.trans (hKend p'.1 hp'.2 z hz').1.symm,
    (hKend p.1 hp.2 z hz').2.trans (hKend p'.1 hp'.2 z hz').2.symm⟩

/-- **Orientation transport for a PSS plane depends only on the endpoints of the path of data.**
Let `H` be a `C⁴` Hamiltonian of period one in time, with globally Lipschitz suspended vector field,
whose one-periodic orbits in a compact set `K` are nondegenerate. Let `u` be a `C³` map of the plane
that solves the Floer equation of the positive PSS plane for `H` on the end `‖w‖ > r`, with finite
energy there and values in `K`, for a `C²` family `J_q(t)` of period one compatible with `ω` on `K`.
Let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data on the plane
with structures taming `ω` which, for `μ ∈ [[a, b]]`, are jointly `C³` along `u` in the parameter
(with `C²` Hamiltonians), equal on the end to `J_q(t)` and to the perturbation of the positive PSS
plane, and with structures compatible with `ω` along `u` on the disc `‖w‖ ≤ r`, with the same data
at `μ = a` and at `μ = b`. Then transporting an orientation of the determinant line of `D_u` for the
data at `a` to `b` along the first path, and along the second path, gives the same orientation of
the determinant line of `D_u` for the data at `b`, once the determinant lines of the equal
operators of the two paths at `a` and at `b` are identified by `LinearMap.detLineCongrOfEq`.

The continuity and the Fredholm property of the two paths of operators, which orientation
transport needs, hold by
`continuousOn_floerConformalSobolevOperator_family` and
`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`, in the namespace
`TauCeti.SymplecticForm`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {r : ℝ} {u : ℝ × ℝ → V} {a b : ℝ}
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hJr₁ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J₁ (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hJr₂ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J₂ (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hKr₁ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks₁ (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₁ (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKr₂ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks₂ (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₂ (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J₁ (μ, z) (u z)))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J₂ (μ, z) (u z)))
    (hu : ContDiff ℝ 3 u) (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hJa : ∀ z, J₁ (a, z) = J₂ (a, z)) (hKsa : ∀ z, Ks₁ (a, z) = Ks₂ (a, z))
    (hKta : ∀ z, Kt₁ (a, z) = Kt₂ (a, z)) (hJb : ∀ z, J₁ (b, z) = J₂ (b, z))
    (hKsb : ∀ z, Ks₁ (b, z) = Ks₂ (b, z)) (hKtb : ∀ z, Kt₁ (b, z) = Kt₂ (b, z))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u) (uIcc a b))
    (hF₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u) (uIcc a b))
    (hF₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u).IsFredholm) :
    detLineOrientationTransport a b hT₂ hF₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b hT₁ hF₁ := by
  funext o
  -- A structure compatible with `ω`, for the Cayley coordinates of the homotopy.
  obtain ⟨J₀, h₀⟩ := ω.exists_compatible
  -- The homotopy from the first path (`σ = 0`) to the second (`σ = 1`): at `(σ, μ)`, the path of
  -- data between the two paths at `μ`, taken at `σ`.
  obtain ⟨hHc, hHF⟩ := continuousOn_and_isFredholm_pssPlane_homotopy ω hH hHs hL hK hJq hJqper
    hJqK hJ₁ hJ₂ hKs₁ hKt₁ hKs₂ hKt₂ hJt₁ hJt₂ hJr₁ hJr₂ hKr₁ hKr₂ hc₁ hc₂ hu huK hF hE hnd h₀
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1) hHc hHF ?_ ?_ ?_ ?_
    hT₁ hF₁ hT₂ hF₂ _ _ o
  · exact fun μ ↦ by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [pathAlmostComplex_one, pathHamiltonian_one]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
      pathHamiltonian_of_eq _ (hKsa _), pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
      pathHamiltonian_of_eq _ (hKsb _), pathHamiltonian_of_eq _ (hKtb _)]

/-- **Orientation transport for a PSS plane around a loop of data is trivial.** Under the
hypotheses of
`TauCeti.SymplecticForm.detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr` on
a single path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of data with the same data at `μ = a` and at `μ = b`,
transporting an orientation of the determinant line of `D_u` from `a` to `b` along the path is the
identification of the determinant lines of the equal operators at `a` and at `b`. So the
determinant lines of a PSS plane are orientable over every loop of data with fixed end values. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_eq_map
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {r : ℝ}
    {u : ℝ × ℝ → V} {a b : ℝ}
    (hJ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hKs : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hJr : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hKr : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hc : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J (μ, z) (u z)))
    (hu : ContDiff ℝ 3 u) (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hJab : ∀ z, J (a, z) = J (b, z)) (hKsab : ∀ z, Ks (a, z) = Ks (b, z))
    (hKtab : ∀ z, Kt (a, z) = Kt (b, z))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data at `a`, along which transport is the
  -- identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, (μ, z).2)) (fun z ↦ Kt (a, (μ, z).2)) u =
        ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, z)) (fun z ↦ Kt (a, z)) u := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  -- The constant path's data at `(μ, z)` are the data at `(a, z)` composed with the map `g` of
  -- `hg`. The empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its own first; the
  -- result then matches the required map `((μ, z), y) ↦ F ((a, z), y)` because `Function.comp`
  -- unfolds definitionally.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr ω hH hHs hL
    hK hJq hJqper hJqK (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2))
    (Kt₂ := fun p ↦ Kt (a, p.2)) hJ
    (fun μ _ z ↦ ((hJ a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :)) hKs hKt
    (fun μ _ z ↦ ((hKs a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z ↦ ((hKt a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hJr (fun _ _ ↦ hJr a ha) hKr (fun _ _ ↦ hKr a ha) hc
    (fun _ _ ↦ hc a ha) hu huK hF hE hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun z ↦ (hJab z).symm) (fun z ↦ (hKsab z).symm) (fun z ↦ (hKtab z).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT hFr _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

/-! ### Paths of data and maps -/

/-- **Moving the maps of a path is moving its data, for a PSS plane.** Let
`μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` be a path of Floer data on the plane and `d` a family of maps, `C³`
at every `(μ, z)` with `μ ∈ I`, with every such `d(μ, ·)` vanishing on the end `‖w‖ > r`. Along
`u`, for `μ ∈ I`, the data read at the target point moved by `d(μ, z)`, with `K_t` corrected by
`-ω(∂t d(μ, z), ·)`, have the operators of the original data along `u + d(μ, ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`). They are the
original data on the end, and they are as regular along `u` as the original data along
`u + d(μ, ·)`: these are the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr` on the moved path, except
taming and compatibility, which for the moved structures along `u` are, by definition, those of the
original structures along `u + d(μ, ·)`. -/
private theorem pssPlane_moved (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {Jq : ℝ → V → AlmostComplexStructure V} {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {r : ℝ} {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {I : Set ℝ}
    (hd : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 3 d (μ, z))
    (hdr : ∀ μ ∈ I, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → d (μ, z) = 0)
    (hJ : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hJr : ∀ μ ∈ I, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hKr : ∀ μ ∈ I, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hu : ContDiff ℝ 3 u) :
    (∀ μ ∈ I, ∀ z, ContDiffAt ℝ 3 (fun q : (ℝ × (ℝ × ℝ)) × V ↦
      (J q.1 (q.2 + d q.1)).toLinearMap.toContinuousLinearMap) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, ContDiffAt ℝ 2 (uncurry fun p y ↦ Ks p (y + d p)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, ContDiffAt ℝ 2 (uncurry fun p y ↦
      Kt p (y + d p) - ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y)
        ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      (fun y ↦ J (μ, z) (y + d (μ, z))) =
        Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im) ∧
    (∀ μ ∈ I, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      (fun y ↦ Ks (μ, z) (y + d (μ, z))) =
          (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        (fun y ↦ Kt (μ, z) (y + d (μ, z)) -
          ω (fderiv ℝ (fun w ↦ d (μ, w)) z stdComplexLineImag) y) =
          fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
    (∀ μ ∈ I, ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) (fun w ↦ u w + d (μ, w)) =
      ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J (μ, z) (y + d (μ, z))).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ Ks (μ, z) (y + d (μ, z)))
        (fun z y ↦ Kt (μ, z) (y + d (μ, z)) -
          ω (fderiv ℝ (fun w ↦ d (μ, w)) z stdComplexLineImag) y) u) := by
  have hEo : IsOpen {z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  -- On the end `d(μ, ·)` vanishes near `z`, with its derivative.
  have hd₀ (μ : ℝ) (hμ : μ ∈ I) (z : ℝ × ℝ) (hz : r < ‖Complex.equivRealProdCLM.symm z‖) :
      d (μ, z) = 0 ∧ fderiv ℝ (fun w ↦ d (μ, w)) z = 0 := by
    have hev : (fun w ↦ d (μ, w)) =ᶠ[𝓝 z] 0 :=
      Filter.eventuallyEq_of_mem (hEo.mem_nhds hz) fun w hw ↦ hdr μ hμ w hw
    exact ⟨hdr μ hμ z hz, by rw [hev.fderiv_eq]; simp⟩
  refine ⟨fun μ hμ z ↦ ?_, fun μ hμ z ↦ ?_, fun μ hμ z ↦ ?_, fun μ hμ z hz ↦ ?_,
    fun μ hμ z hz ↦ ?_, fun μ hμ ↦ ?_⟩
  · exact ContDiffAt.comp_prodMk_add (g := fun q : (ℝ × (ℝ × ℝ)) × V ↦
      (J q.1 q.2).toLinearMap.toContinuousLinearMap) (hJ μ hμ z) (hd μ hμ z)
  · exact ContDiffAt.comp_prodMk_add (g := uncurry Ks) (hKs μ hμ z)
      ((hd μ hμ z).of_le (by norm_num))
  · exact ω.contDiffAt_uncurry_comp_add_sub_fderiv (hKt μ hμ z) (hd μ hμ z) (by norm_num)
  · simp only [(hd₀ μ hμ z hz).1, add_zero]
    exact hJr μ hμ z hz
  · simp only [(hd₀ μ hμ z hz).1, (hd₀ μ hμ z hz).2, add_zero, zero_apply, map_zero,
      LinearMap.zero_apply, sub_zero]
    exact hKr μ hμ z hz
  · -- Along `u + d(μ, ·)` the operator is that of the moved data along `u`.
    refine ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right MeasurableSet.univ _ _ _
      (fun z _ ↦ (hu.differentiable (by norm_num)) z)
      (fun z _ ↦ ((hd μ hμ z).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)) fun z _ ↦ ?_
    exact (((hKt μ hμ z).comp (u z + d (μ, z)) (contDiffAt_const.prodMk contDiffAt_id)).eventually
      (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)

/-- **Orientation transport for a PSS plane depends only on the endpoints of the path of data and
maps.** Let `H`, `J_q(t)` and `u` be as in
`detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr`, and let
`μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data on the plane with
structures taming `ω`, equal for `μ ∈ [[a, b]]` on the end `‖w‖ > r` to `J_q(t)` and to the
perturbation of the positive PSS plane. Let `d_i` be two families of maps, jointly `C³` in `(μ, z)`
on `[[a, b]] × ℝ²`, with every `d_i(μ, ·)` for `μ ∈ [[a, b]]` vanishing on the end, and consider
the paths of maps `u + d_i(μ, ·)`, which need not solve the Floer equation over the disc. Suppose
that for `μ ∈ [[a, b]]` the data are `C³` (with `C²` Hamiltonians) along them jointly in the
parameter, the domain point and the target point, and that the structures are compatible with `ω`
along them on the disc, that the two paths have the same data and the same maps
at `μ = a` and at `μ = b`, and that the operators `D_{u + d_i(μ, ·)}` of the paths are continuous
in `μ` and Fredholm on `[[a, b]]`. Then transporting an orientation of the determinant line of the
operator at `a` to `b` along the first path, and along the second path, gives the same orientation
of the determinant line of the operator at `b`, once the determinant lines of the equal operators
of the two paths at `a` and at `b` are identified by `LinearMap.detLineCongrOfEq`.

Moving the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): along
`u + d(μ, ·)` the operator is that along `u` of the data read at the target point moved by
`d(μ, z)`, with `K_t` corrected by `-ω(∂t d(μ, z), ·)`. So this is the statement along `u` for
the two moved paths of data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_congr
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {r : ℝ} {u : ℝ × ℝ → V}
    {d₁ d₂ : ℝ × (ℝ × ℝ) → V} {a b : ℝ} (hd₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3 d₁ (μ, z))
    (hd₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3 d₂ (μ, z))
    (hd₁r : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → d₁ (μ, z) = 0)
    (hd₂r : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → d₂ (μ, z) = 0)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₁ (μ, z)))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₂ (μ, z)))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z + d₁ (μ, z)))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z + d₁ (μ, z)))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z + d₂ (μ, z)))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z + d₂ (μ, z)))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hJr₁ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J₁ (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hJr₂ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J₂ (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hKr₁ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks₁ (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₁ (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKr₂ : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks₂ (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₂ (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J₁ (μ, z) (u z + d₁ (μ, z))))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J₂ (μ, z) (u z + d₂ (μ, z))))
    (hu : ContDiff ℝ 3 u) (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hJa : ∀ z, J₁ (a, z) = J₂ (a, z)) (hKsa : ∀ z, Ks₁ (a, z) = Ks₂ (a, z))
    (hKta : ∀ z, Kt₁ (a, z) = Kt₂ (a, z)) (hda : ∀ z, d₁ (a, z) = d₂ (a, z))
    (hJb : ∀ z, J₁ (b, z) = J₂ (b, z)) (hKsb : ∀ z, Ks₁ (b, z) = Ks₂ (b, z))
    (hKtb : ∀ z, Kt₁ (b, z) = Kt₂ (b, z)) (hdb : ∀ z, d₁ (b, z) = d₂ (b, z))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)) (uIcc a b))
    (hF₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)) (uIcc a b))
    (hF₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT₂ hF₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a b hT₁ hF₁ := by
  obtain ⟨hJ₁', hKs₁', hKt₁', hJr₁', hKr₁', heq₁⟩ :=
    pssPlane_moved ω hd₁ hd₁r hJ₁ hKs₁ hKt₁ hJr₁ hKr₁ hu
  obtain ⟨hJ₂', hKs₂', hKt₂', hJr₂', hKr₂', heq₂⟩ :=
    pssPlane_moved ω hd₂ hd₂r hJ₂ hKs₂ hKt₂ hJr₂ hKr₂ hu
  -- Along `u`, transport along the two moved paths of data agrees.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr ω hH hHs hL
    hK hJq hJqper hJqK (J₁ := fun p y ↦ J₁ p (y + d₁ p)) (J₂ := fun p y ↦ J₂ p (y + d₂ p))
    hJ₁' hJ₂' hKs₁' hKt₁' hKs₂' hKt₂' (fun p y ↦ hJt₁ p _) (fun p y ↦ hJt₂ p _) hJr₁' hJr₂' hKr₁'
    hKr₂' hc₁ hc₂ hu huK hF hE hnd
    (fun z ↦ by simp only [hJa, hda]) (fun z ↦ by simp only [hKsa, hda])
    (fun z ↦ by simp only [hKta, hda]) (fun z ↦ by simp only [hJb, hdb])
    (fun z ↦ by simp only [hKsb, hdb]) (fun z ↦ by simp only [hKtb, hdb])
    (hT₁.congr fun μ hμ ↦ (heq₁ μ hμ).symm) (fun μ hμ ↦ heq₁ μ hμ ▸ hF₁ μ hμ)
    (hT₂.congr fun μ hμ ↦ (heq₂ μ hμ).symm) (fun μ hμ ↦ heq₂ μ hμ ▸ hF₂ μ hμ)
  -- Transport along each path of maps is transport along its moved path of data.
  exact detLineOrientationTransport_comp_map_eq_of_eqOn heq₁ heq₂ hT₁ hF₁ hT₂ hF₂ _ _ key

/-- **Orientation transport for a PSS plane around a loop of data and maps is trivial.** Under the
hypotheses of `detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_congr` on
a single path of data `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` and maps `μ ↦ u + d(μ, ·)`, with the same data
and the same map at `μ = a` and at `μ = b`, transporting an orientation of the determinant line of
the operator at `a` to `b` along the path is the identification of the determinant lines of the
equal operators at `a` and at `b`. So the determinant lines of a PSS plane are orientable over
every loop of data and maps with fixed end values. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_eq_map
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {r : ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {a b : ℝ}
    (hd : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3 d (μ, z))
    (hdr : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → d (μ, z) = 0)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hJr : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J (μ, z) = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hKr : ∀ μ ∈ uIcc a b, ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks (μ, z) = (fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hc : ∀ μ ∈ uIcc a b, ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r →
      ω.Compatible (J (μ, z) (u z + d (μ, z))))
    (hu : ContDiff ℝ 3 u) (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hJab : ∀ z, J (a, z) = J (b, z)) (hKsab : ∀ z, Ks (a, z) = Ks (b, z))
    (hKtab : ∀ z, Kt (a, z) = Kt (b, z)) (hdab : ∀ z, d (a, z) = d (b, z))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab, hdab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data and the map at `a`, along which
  -- transport is the identity. Its data and map at `(μ, z)` are those at `(a, z)` composed with the
  -- maps `g` and `g'`; the empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its own
  -- first, and the result then matches the required map because `Function.comp` unfolds
  -- definitionally.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, (μ, z).2)) (fun z ↦ Kt (a, (μ, z).2)) (fun w ↦ u w + d (a, (μ, w).2)) =
        ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, z)) (fun z ↦ Kt (a, z)) fun w ↦ u w + d (a, w) := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : ℝ × (ℝ × ℝ) ↦ (a, p.2) := contDiff_const.prodMk contDiff_snd
  have hg' : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  have key := detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_fun_add_congr ω
    hH hHs hL hK hJq hJqper hJqK (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2))
    (Kt₂ := fun p ↦ Kt (a, p.2)) (d₂ := fun p ↦ d (a, p.2)) hd
    (fun μ _ z ↦ ((hd a ha z).comp (μ, z) (hg.of_le le_top).contDiffAt :)) hdr
    (fun _ _ ↦ hdr a ha) hJ
    (fun μ _ z ↦ ((hJ a ha z).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    hKs hKt
    (fun μ _ z ↦ ((hKs a ha z).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    (fun μ _ z ↦ ((hKt a ha z).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hJr (fun _ _ ↦ hJr a ha) hKr (fun _ _ ↦ hKr a ha) hc
    (fun _ _ ↦ hc a ha) hu
    huK hF hE hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun z ↦ (hJab z).symm)
    (fun z ↦ (hKsab z).symm) (fun z ↦ (hKtab z).symm) (fun z ↦ (hdab z).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT hFr _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

end TauCeti.SymplecticForm
