/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Sphere.Orientation

/-!
# Orientation transport along the capped comparison family

The comparison between the pair-of-pants product and the quantum product counts the solutions of
a one-parameter family of Floer problems on the sphere with three poles, `0`, `1` and `∞` in the
coordinate `w` of `ℂ`: the members `R ≥ 0` carry the Hamiltonian data `K_R`
(`TauCeti.Floer.cappedComparisonPerturbation`) and the almost complex structures `J_R`
(`TauCeti.Floer.cappedComparisonAlmostComplex`). The member `R = 0` is the unperturbed problem
with the domain-independent structure `J₀`, the members `2/3 ≤ R ≤ 3/2` form a collar on which the
data do not change, and for large `R` three necks of length `R - 1` are inserted. For a map `u`
of the plane chart into a finite-dimensional symplectic inner product space `(V, ω)`, the
linearized operator `D_u` of every member, realized from `W^{1,2}` of the sphere to `L²`, is
Fredholm (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedComparison`).
Orienting the moduli spaces of the family, and so counting the boundary of its one-dimensional
moduli spaces with signs, starts from orientations of the determinant lines of these operators,
transported along the family parameter.

This file supplies that transport.

* **Continuity.** The operators `D_u` of the members depend continuously on `R`
  (`TauCeti.SymplecticForm.continuous_floerConformalSobolevOperator_cappedComparison`), for `C¹`
  structures on the ends, `C²` Hamiltonians and a `C¹` map `u`. The data are jointly smooth in
  `R`, and over a compact set of members they are `J₀` and the zero perturbation outside one disc
  (`TauCeti.SymplecticForm.exists_forall_cappedComparison_eq_base`), which is the hypothesis of
  the continuity of families on the sphere
  (`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_sphereWeight_family`).
  Hence orientations of the determinant lines are transported along the family
  (`TauCeti.detLineOrientationTransport`).
* **Independence of the path.** Transport along the family from `a` to `b` agrees with transport
  along any other path of data on the sphere with the structure `J₀` and the zero perturbation
  near `∞` that has the data of the members `a` and `b` at its endpoints
  (`detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_congr`, in the
  namespace `TauCeti.SymplecticForm`). This is the invariance of transport on the sphere under
  homotopies of data
  (`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr`, in the
  namespace `TauCeti.SymplecticForm`) applied to the family.
* **The collar.** Across the collar `2/3 ≤ R ≤ 3/2` transport is the identification of the
  determinant lines of the equal operators (in the namespace `TauCeti.SymplecticForm`,
  `detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_eq_map_of_mem_Icc`).
* **Paths of maps.** The moduli spaces of the family vary the map as well as the member, so
  orientations are also transported along the family with a family of maps `u + d(R, ·)`, for `d`
  jointly smooth and every `d(R, ·)` vanishing near `∞`. The operators of the members along these
  maps depend continuously on `R`
  (`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_cappedComparison_fun_add`),
  as the operators along `u + d(R, ·)` are those along `u` of the data moved by `d`
  (`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_sphereWeight_fun_add_family`).
  Transport along the family with such maps agrees with transport along any other path of data and
  maps on the sphere with the same endpoints
  (`detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_fun_add_congr`, in
  the namespace `TauCeti.SymplecticForm`), by the invariance of transport on the sphere along paths
  of data and maps
  (`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_congr`). Across
  the collar, along a family of maps with the same map at both ends, transport is the
  identification of the determinant lines of the equal operators (in the namespace
  `TauCeti.SymplecticForm`,
  `detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_fun_add_eq_map`).

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

open Complex Function Set TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {J₀ : AlmostComplexStructure V}
  {J : Puncture → ℝ → V → AlmostComplexStructure V}

/-- The data of the capped comparison family, read at `((R, z), y)` as a path of data on the
plane, are as smooth as the data on the ends, jointly in the family parameter, the domain point
and the target point. -/
private theorem contDiff_cappedComparison_data {ω : SymplecticForm V} (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t x, ω.Tames (J q t x)) {n m : ℕ∞} (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ n fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ m (uncurry (H q))) :
    (ContDiff ℝ n fun p : (ℝ × (ℝ × ℝ)) × V ↦ (cappedComparisonAlmostComplex h₀ J hJ p.1.1
      (equivRealProdCLM.symm p.1.2) p.2).toLinearMap.toContinuousLinearMap) ∧
    ∀ v : ℂ, ContDiff ℝ m fun p : (ℝ × (ℝ × ℝ)) × V ↦
      cappedComparisonPerturbation H p.1.1 (equivRealProdCLM.symm p.1.2) p.2 v := by
  have he {k : ℕ∞} : ContDiff ℝ k fun p : (ℝ × (ℝ × ℝ)) × V ↦ (p.1.1, (p.1.2, p.2)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  exact ⟨(contDiff_cappedComparisonAlmostComplex h₀ hJ hJp hJs).comp he,
    fun v ↦ (contDiff_cappedComparisonPerturbation_apply hH hHs v).comp he⟩

/-- **The linearized operators along the capped comparison family are continuous in the family
parameter.** Let `J₀` be `ω`-compatible, let `J_q(t, x)` be period-one `C¹` families of `ω`-tame
structures on the three ends, and let `H_q` be period-one `C²` Hamiltonians. For every `C¹` map
`u` of the plane chart of the three-pole sphere, the realization of the linearized operator `D_u`
of the data `K_R` and `J_R` from `W^{1,2}` of the sphere to `L²` depends continuously on `R`. -/
theorem continuous_floerConformalSobolevOperator_cappedComparison
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) :
    Continuous fun R ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (cappedComparisonAlmostComplex h₀ J hJ R
        (equivRealProdCLM.symm z) y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y I) u := by
  refine continuous_iff_continuousAt.2 fun R₀ ↦ ?_
  obtain ⟨T, hJ₀, hK₀⟩ := exists_forall_cappedComparison_eq_base (H := H) h₀ hJ
    (isCompact_closedBall R₀ 1)
  obtain ⟨hJc, hKc⟩ := contDiff_cappedComparison_data h₀ hJ hJp hJs hH hHs
  exact (ω.continuousOn_floerConformalSobolevOperator_sphereWeight_family
    (J := fun p y ↦ cappedComparisonAlmostComplex h₀ J hJ p.1 (equivRealProdCLM.symm p.2) y)
    (Ks := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y 1)
    (Kt := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y I)
    hJ₀ (fun R hR z hz y ↦ hK₀ R hR z hz y 1) (fun R hR z hz y ↦ hK₀ R hR z hz y I)
    (fun _ _ _ ↦ hJc.contDiffAt) (fun _ _ _ ↦ (hKc 1).contDiffAt)
    (fun _ _ _ ↦ (hKc I).contDiffAt) hu).continuousAt
    (Metric.closedBall_mem_nhds R₀ one_pos)

/-- **Orientation transport along the capped comparison family depends only on the endpoints.**
Let `J₀` be `ω`-compatible, let `J_q(t, x)` be period-one `C³` families of `ω`-compatible
structures on the three ends, let `H_q` be period-one `C⁴` Hamiltonians, and let `u` be a `C³` map
of the plane chart of the three-pole sphere. Let `μ ↦ (J'_μ, K'_{s,μ}, K'_{t,μ})` be a path of
Floer data on the plane with `ω`-tame structures which for `μ ∈ [[a, b]]` are the structure `J₀`
and the zero perturbation on `‖w‖ ≥ T'`, are `C³` (with `C⁴` Hamiltonians) jointly in the
parameter, the domain point and the target point along the graph of `u`, and are compatible with
`ω` along `u`, and whose operators `D_u` from `W^{1,2}` of the sphere to `L²` are continuous in `μ`
and Fredholm on `[[a, b]]`. Suppose that at `μ = a` and at `μ = b` the path has the data `J_R` and
`K_R` of the members `R = a` and `R = b` of the comparison family. Then transporting an orientation
of the determinant line of `D_u` for the member `a` to the member `b` along the comparison family,
and along the path, gives the same orientation of the determinant line of `D_u` for the member `b`,
once the determinant lines of the equal operators at `a` and at `b` are identified by
`LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_congr
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q)))
    {J' : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × (ℝ × ℝ) → V → ℝ}
    {T' : ℝ} {u : ℝ × ℝ → V} {a b : ℝ}
    (hJ₀' : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T' ≤ ‖z‖ → ∀ y, J' (μ, z) y = J₀)
    (hKs₀' : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T' ≤ ‖z‖ → ∀ y, Ks' (μ, z) y = 0)
    (hKt₀' : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T' ≤ ‖z‖ → ∀ y, Kt' (μ, z) y = 0)
    (hJ' : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs' : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks') ((μ, z), u z))
    (hKt' : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt') ((μ, z), u z))
    (hJt' : ∀ p y, ω.Tames (J' p y))
    (hc' : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J' (μ, z) (u z))) (hu : ContDiff ℝ 3 u)
    (hJa : ∀ z, J' (a, z) = cappedComparisonAlmostComplex h₀ J hJ a (equivRealProdCLM.symm z))
    (hKsa : ∀ z, Ks' (a, z) =
      fun y ↦ cappedComparisonPerturbation H a (equivRealProdCLM.symm z) y 1)
    (hKta : ∀ z, Kt' (a, z) =
      fun y ↦ cappedComparisonPerturbation H a (equivRealProdCLM.symm z) y I)
    (hJb : ∀ z, J' (b, z) = cappedComparisonAlmostComplex h₀ J hJ b (equivRealProdCLM.symm z))
    (hKsb : ∀ z, Ks' (b, z) =
      fun y ↦ cappedComparisonPerturbation H b (equivRealProdCLM.symm z) y 1)
    (hKtb : ∀ z, Kt' (b, z) =
      fun y ↦ cappedComparisonPerturbation H b (equivRealProdCLM.symm z) y I)
    (hT' : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) u) (uIcc a b))
    (hFr' : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) u).IsFredholm) :
    detLineOrientationTransport a b hT' hFr' ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b
          ((ω.continuous_floerConformalSobolevOperator_cappedComparison h₀ hJ hJp
            (fun q ↦ (hJs q).of_le (by norm_num)) hH (fun q ↦ (hHs q).of_le (by norm_num))
            (hu.of_le (by norm_num))).continuousOn)
          (fun R _ ↦ ω.isFredholm_floerConformalSobolevOperator_cappedComparison h₀ hJ hJc hJp
            hJs hH hHs R hu) := by
  obtain ⟨T, hJ₀, hK₀⟩ := exists_forall_cappedComparison_eq_base (H := H) h₀ hJ
    (isCompact_uIcc (a := a) (b := b))
  obtain ⟨hJf, hKf⟩ := contDiff_cappedComparison_data h₀ hJ hJp hJs hH hHs
  exact detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr ω
    (J₁ := fun p y ↦ cappedComparisonAlmostComplex h₀ J hJ p.1 (equivRealProdCLM.symm p.2) y)
    (Ks₁ := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y 1)
    (Kt₁ := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y I)
    hJ₀ (fun R hR z hz y ↦ hK₀ R hR z hz y 1) (fun R hR z hz y ↦ hK₀ R hR z hz y I)
    hJ₀' hKs₀' hKt₀' (fun _ _ _ ↦ hJf.contDiffAt) hJ' (fun _ _ _ ↦ (hKf 1).contDiffAt)
    (fun _ _ _ ↦ (hKf I).contDiffAt) hKs' hKt'
    (fun _ _ ↦ (compatible_cappedComparisonAlmostComplex h₀ hJc _ _ _).tames) hJt'
    (fun R _ z ↦ compatible_cappedComparisonAlmostComplex h₀ hJc R _ _) hc' hu
    (fun z ↦ (hJa z).symm) (fun z ↦ (hKsa z).symm) (fun z ↦ (hKta z).symm)
    (fun z ↦ (hJb z).symm) (fun z ↦ (hKsb z).symm) (fun z ↦ (hKtb z).symm) _ _ hT' hFr'

/-- **Orientation transport across the collar of the capped comparison family is trivial.** Under
the hypotheses of `isFredholm_floerConformalSobolevOperator_cappedComparison`, for every `C³` map
`u` of the plane chart of the three-pole sphere and any two members `a` and `b` of the collar
`2/3 ≤ R ≤ 3/2`, where the data of the family do not depend on `R`, transporting an orientation
of the determinant line of `D_u` from the member `a` to the member `b` along the family is the
identification of the determinant lines of the equal operators. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_eq_map_of_mem_Icc
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u) {a b : ℝ} (ha : a ∈ Icc (2 / 3 : ℝ) (3 / 2))
    (hb : b ∈ Icc (2 / 3 : ℝ) (3 / 2)) :
    ∀ o, detLineOrientationTransport a b
        ((ω.continuous_floerConformalSobolevOperator_cappedComparison h₀ hJ hJp
          (fun q ↦ (hJs q).of_le (by norm_num)) hH (fun q ↦ (hHs q).of_le (by norm_num))
          (hu.of_le (by norm_num))).continuousOn)
        (fun R _ ↦ ω.isFredholm_floerConformalSobolevOperator_cappedComparison h₀ hJ hJc hJp
          hJs hH hHs R hu) o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by
        simp only [cappedComparisonAlmostComplex_of_mem_Icc h₀ ha,
          cappedComparisonAlmostComplex_of_mem_Icc h₀ hb,
          cappedComparisonPerturbation_of_mem_Icc H ha,
          cappedComparisonPerturbation_of_mem_Icc H hb])) o := by
  -- The path of operators is named through its continuity proof, so that unification does not
  -- have to recover it from its value at `a`.
  intro o
  refine detLineOrientationTransport_eq_map_of_forall_eq
    ((ω.continuous_floerConformalSobolevOperator_cappedComparison h₀ hJ hJp
      (fun q ↦ (hJs q).of_le (by norm_num)) hH (fun q ↦ (hHs q).of_le (by norm_num))
      (hu.of_le (by norm_num))).continuousOn) _ (fun R hR ↦ ?_) o
  have hR' := uIcc_subset_Icc ha hb hR
  simp only [cappedComparisonAlmostComplex_of_mem_Icc h₀ ha,
    cappedComparisonAlmostComplex_of_mem_Icc h₀ hR', cappedComparisonPerturbation_of_mem_Icc H ha,
    cappedComparisonPerturbation_of_mem_Icc H hR']

/-! ### Paths of maps -/

/-- **The linearized operators along the capped comparison family and a family of maps are
continuous in the family parameter.** Let `J₀` be `ω`-compatible, let `J_q(t, x)` be period-one
`C¹` families of `ω`-tame structures on the three ends, and let `H_q` be period-one `C²`
Hamiltonians. Let `u` be a `C¹` map of the plane chart of the three-pole sphere and `d` a family of
maps, `C³` jointly in `(R, z)` at every member `R` of a set `s`, with every `d(R, ·)` vanishing on
`‖w‖ ≥ R₀`. Then the realization of the linearized operator of the data `K_R` and `J_R` along
`u + d(R, ·)`, from `W^{1,2}` of the sphere to `L²`, depends continuously on `R ∈ s`. -/
theorem continuousOn_floerConformalSobolevOperator_cappedComparison_fun_add
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {s : Set ℝ} {R₀ : ℝ}
    (hd : ∀ R ∈ s, ∀ z, ContDiffAt ℝ 3 d (R, z))
    (hd₀ : ∀ R ∈ s, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d (R, z) = 0) (hu : ContDiff ℝ 1 u) :
    ContinuousOn (fun R ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (cappedComparisonAlmostComplex h₀ J hJ R
        (equivRealProdCLM.symm z) y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y I)
      fun w ↦ u w + d (R, w)) s := by
  -- Near each member the data are `J₀` and the zero perturbation off one disc.
  intro R₁ hR₁
  obtain ⟨T, hJ₀, hK₀⟩ := exists_forall_cappedComparison_eq_base (H := H) h₀ hJ
    (isCompact_closedBall R₁ 1)
  obtain ⟨hJf, hKf⟩ := contDiff_cappedComparison_data h₀ hJ hJp hJs hH hHs
  exact ((ω.continuousOn_floerConformalSobolevOperator_sphereWeight_fun_add_family
    (s := s ∩ Metric.closedBall R₁ 1)
    (J := fun p y ↦ cappedComparisonAlmostComplex h₀ J hJ p.1 (equivRealProdCLM.symm p.2) y)
    (Ks := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y 1)
    (Kt := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y I)
    (fun R hR ↦ hJ₀ R hR.2) (fun R hR z hz y ↦ hK₀ R hR.2 z hz y 1)
    (fun R hR z hz y ↦ hK₀ R hR.2 z hz y I) (fun R hR ↦ hd R hR.1) (fun R hR ↦ hd₀ R hR.1)
    (fun _ _ _ ↦ hJf.contDiffAt) (fun _ _ _ ↦ (hKf 1).contDiffAt)
    (fun _ _ _ ↦ (hKf I).contDiffAt) hu) R₁
    ⟨hR₁, Metric.mem_closedBall_self zero_le_one⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s (Metric.closedBall_mem_nhds R₁ one_pos))

/-- **Orientation transport along the capped comparison family and a path of maps depends only on
the endpoints.** Let `J₀` be `ω`-compatible, let `J_q(t, x)` be period-one `C³` families of
`ω`-compatible structures on the three ends, let `H_q` be period-one `C⁴` Hamiltonians, and let
`u` be a `C³` map of the plane chart of the three-pole sphere. Let `d` be a family of maps, jointly
`C⁵` in `(R, z)` on `[[a, b]] × ℂ`, with every `d(R, ·)` vanishing on `‖w‖ ≥ R₀`, so that the
members `R ∈ [[a, b]]` of the comparison family along the maps `u + d(R, ·)` form a continuous path
of Fredholm operators. Let `μ ↦ (J'_μ, K'_{s,μ}, K'_{t,μ})` be a path of Floer data on the plane
with `ω`-tame structures which for `μ ∈ [[a, b]]` are the structure `J₀` and the zero perturbation
on `‖w‖ ≥ T'`, and `d'` a family of maps with the same regularity and support as `d`. Suppose that
along the maps `u + d'(μ, ·)` the data are `C³` (with `C⁴` Hamiltonians) jointly in the parameter,
the domain point and the target point, and compatible with `ω`, and that their operators from
`W^{1,2}` of the sphere to `L²` are continuous in `μ` and Fredholm on `[[a, b]]`. Suppose that at
`μ = a` and at `μ = b` the path has the data `J_R` and `K_R` of the members `R = a` and `R = b`,
and that `d'` agrees with `d` there. Then transporting an orientation of the determinant line of
the operator of the member `a` along `u + d(a, ·)` to the member `b` along `u + d(b, ·)`, along the
comparison family with the maps `u + d(R, ·)`, and along the path of data and maps, gives the same
orientation, once the determinant lines of the equal operators at `a` and at `b` are identified by
`LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_fun_add_congr
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q)))
    {J' : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × (ℝ × ℝ) → V → ℝ}
    {T' : ℝ} {u : ℝ × ℝ → V} {d d' : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ}
    (hJ₀' : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T' ≤ ‖z‖ → ∀ y, J' (μ, z) y = J₀)
    (hKs₀' : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T' ≤ ‖z‖ → ∀ y, Ks' (μ, z) y = 0)
    (hKt₀' : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T' ≤ ‖z‖ → ∀ y, Kt' (μ, z) y = 0)
    (hd : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 5 d (μ, z))
    (hd' : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 5 d' (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d (μ, z) = 0)
    (hd₀' : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d' (μ, z) = 0)
    (hJ' : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d' (μ, z)))
    (hKs' : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks') ((μ, z), u z + d' (μ, z)))
    (hKt' : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt') ((μ, z), u z + d' (μ, z)))
    (hJt' : ∀ p y, ω.Tames (J' p y))
    (hc' : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J' (μ, z) (u z + d' (μ, z))))
    (hu : ContDiff ℝ 3 u)
    (hJa : ∀ z, J' (a, z) = cappedComparisonAlmostComplex h₀ J hJ a (equivRealProdCLM.symm z))
    (hKsa : ∀ z, Ks' (a, z) =
      fun y ↦ cappedComparisonPerturbation H a (equivRealProdCLM.symm z) y 1)
    (hKta : ∀ z, Kt' (a, z) =
      fun y ↦ cappedComparisonPerturbation H a (equivRealProdCLM.symm z) y I)
    (hda : ∀ z, d (a, z) = d' (a, z))
    (hJb : ∀ z, J' (b, z) = cappedComparisonAlmostComplex h₀ J hJ b (equivRealProdCLM.symm z))
    (hKsb : ∀ z, Ks' (b, z) =
      fun y ↦ cappedComparisonPerturbation H b (equivRealProdCLM.symm z) y 1)
    (hKtb : ∀ z, Kt' (b, z) =
      fun y ↦ cappedComparisonPerturbation H b (equivRealProdCLM.symm z) y I)
    (hdb : ∀ z, d (b, z) = d' (b, z))
    (hT' : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) fun w ↦ u w + d' (μ, w)) (uIcc a b))
    (hFr' : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks' (μ, z)) (fun z ↦ Kt' (μ, z)) fun w ↦ u w + d' (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT' hFr' ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a b
          (ω.continuousOn_floerConformalSobolevOperator_cappedComparison_fun_add h₀ hJ hJp
            (fun q ↦ (hJs q).of_le (by norm_num)) hH (fun q ↦ (hHs q).of_le (by norm_num))
            (fun R hR z ↦ (hd R hR z).of_le (by norm_num)) hd₀ (hu.of_le (by norm_num)))
          (fun R hR ↦ ω.isFredholm_floerConformalSobolevOperator_cappedComparison h₀ hJ hJc hJp
            hJs hH hHs R (hu.add (contDiff_iff_contDiffAt.2 fun z ↦
              ((hd R hR z).comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
                (by norm_num)))) := by
  obtain ⟨T, hJ₀, hK₀⟩ := exists_forall_cappedComparison_eq_base (H := H) h₀ hJ
    (isCompact_uIcc (a := a) (b := b))
  obtain ⟨hJf, hKf⟩ := contDiff_cappedComparison_data h₀ hJ hJp hJs hH hHs
  exact detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_congr ω
    (J₁ := fun p y ↦ cappedComparisonAlmostComplex h₀ J hJ p.1 (equivRealProdCLM.symm p.2) y)
    (Ks₁ := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y 1)
    (Kt₁ := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y I)
    hJ₀ (fun R hR z hz y ↦ hK₀ R hR z hz y 1) (fun R hR z hz y ↦ hK₀ R hR z hz y I)
    hJ₀' hKs₀' hKt₀' hd hd' hd₀ hd₀' (fun _ _ _ ↦ hJf.contDiffAt) hJ'
    (fun _ _ _ ↦ (hKf 1).contDiffAt) (fun _ _ _ ↦ (hKf I).contDiffAt) hKs' hKt'
    (fun _ _ ↦ (compatible_cappedComparisonAlmostComplex h₀ hJc _ _ _).tames) hJt'
    (fun R _ z ↦ compatible_cappedComparisonAlmostComplex h₀ hJc R _ _) hc' hu
    (fun z ↦ (hJa z).symm) (fun z ↦ (hKsa z).symm) (fun z ↦ (hKta z).symm) hda
    (fun z ↦ (hJb z).symm) (fun z ↦ (hKsb z).symm) (fun z ↦ (hKtb z).symm) hdb _ _ hT' hFr'

/-- **Orientation transport across the collar of the capped comparison family along a loop of
maps is trivial.** Under the hypotheses of
`isFredholm_floerConformalSobolevOperator_cappedComparison`, let `u` be a `C³` map of the plane
chart of the three-pole sphere and `d` a family of maps, jointly `C⁵` in `(R, z)` on
`[[a, b]] × ℂ`, with every `d(R, ·)` vanishing on `‖w‖ ≥ R₀`. For any two members `a` and `b` of
the collar `2/3 ≤ R ≤ 3/2`, where the data of the family do not depend on `R`, with
`d(a, ·) = d(b, ·)`, transporting an orientation of the determinant line of the operator of the
member `a` along `u + d(a, ·)` to the member `b` along the family with the maps `u + d(R, ·)` is the
identification of the determinant lines of the equal operators. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_cappedComparison_fun_add_eq_map
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 3 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q)))
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ} (hu : ContDiff ℝ 3 u)
    (hd : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 5 d (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d (μ, z) = 0)
    (ha : a ∈ Icc (2 / 3 : ℝ) (3 / 2)) (hb : b ∈ Icc (2 / 3 : ℝ) (3 / 2))
    (hdab : ∀ z, d (a, z) = d (b, z)) :
    ∀ o, detLineOrientationTransport a b
        (ω.continuousOn_floerConformalSobolevOperator_cappedComparison_fun_add h₀ hJ hJp
          (fun q ↦ (hJs q).of_le (by norm_num)) hH (fun q ↦ (hHs q).of_le (by norm_num))
          (fun R hR z ↦ (hd R hR z).of_le (by norm_num)) hd₀ (hu.of_le (by norm_num)))
        (fun R hR ↦ ω.isFredholm_floerConformalSobolevOperator_cappedComparison h₀ hJ hJc hJp
          hJs hH hHs R (hu.add (contDiff_iff_contDiffAt.2 fun z ↦
            ((hd R hR z).comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
              (by norm_num)))) o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by
        simp only [cappedComparisonAlmostComplex_of_mem_Icc h₀ ha,
          cappedComparisonAlmostComplex_of_mem_Icc h₀ hb,
          cappedComparisonPerturbation_of_mem_Icc H ha,
          cappedComparisonPerturbation_of_mem_Icc H hb, hdab])) o := by
  obtain ⟨T, hJ₀, hK₀⟩ := exists_forall_cappedComparison_eq_base (H := H) h₀ hJ
    (isCompact_uIcc (a := a) (b := b))
  obtain ⟨hJf, hKf⟩ := contDiff_cappedComparison_data h₀ hJ hJp hJs hH hHs
  -- In the collar the members `a` and `b` have the same data, so the path is a loop of data and
  -- maps on the sphere.
  exact detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_eq_map ω
    (J := fun p y ↦ cappedComparisonAlmostComplex h₀ J hJ p.1 (equivRealProdCLM.symm p.2) y)
    (Ks := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y 1)
    (Kt := fun p y ↦ cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y I)
    hJ₀ (fun R hR z hz y ↦ hK₀ R hR z hz y 1) (fun R hR z hz y ↦ hK₀ R hR z hz y I) hd hd₀
    (fun _ _ _ ↦ hJf.contDiffAt) (fun _ _ _ ↦ (hKf 1).contDiffAt)
    (fun _ _ _ ↦ (hKf I).contDiffAt)
    (fun _ _ ↦ (compatible_cappedComparisonAlmostComplex h₀ hJc _ _ _).tames)
    (fun R _ z ↦ compatible_cappedComparisonAlmostComplex h₀ hJc R _ _) hu
    (fun _ ↦ by simp only [cappedComparisonAlmostComplex_of_mem_Icc h₀ ha,
      cappedComparisonAlmostComplex_of_mem_Icc h₀ hb])
    (fun _ ↦ by simp only [cappedComparisonPerturbation_of_mem_Icc H ha,
      cappedComparisonPerturbation_of_mem_Icc H hb])
    (fun _ ↦ by simp only [cappedComparisonPerturbation_of_mem_Icc H ha,
      cappedComparisonPerturbation_of_mem_Icc H hb]) hdab _ _

end TauCeti.SymplecticForm
