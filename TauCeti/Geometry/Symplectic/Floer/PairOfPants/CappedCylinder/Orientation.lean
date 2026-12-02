/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Orientation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Orientation transport along the pair of pants capped at `1`

The unit of the pair-of-pants product is the count of negative PSS planes, and the unit property
is proved with the *capping family*: plumbing the negative PSS plane with Hamiltonian `H_1` into
the input end at `1` of the pair of pants with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of
length `L > 4`, gives a Floer datum on the standard cylinder with components
`TauCeti.Floer.cappedCylinderComponent Hb L 1` and `TauCeti.Floer.cappedCylinderComponent Hb L I`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`). It is `H_0(t) dt` and `H_∞(t) dt`
on the two ends, whatever `L`. Along a map `u` of the cylinder asymptotic to nondegenerate
one-periodic orbits, the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized
Floer operator of every member is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_cappedCylinderComponent`). Orienting the
moduli spaces of the family, and so counting the boundary of its one-dimensional moduli spaces
with signs, starts from orientations of the determinant lines of these operators, transported
along the neck length.

This file supplies that transport, for almost complex structures `J_L` that may also depend on
the neck length, jointly `C¹` in the neck length, the cylinder point and the target point on the
neck lengths `L > 4`, and equal to `J₋(L, t)` and `J₊(L, t)` on the two ends `|s| ≥ R`.

* **Continuity.** The operators `D_u` of the members depend continuously on `L > 4`
  (`TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_cappedCylinderComponent`). The data
  are smooth in the neck length only for `L > 4`, while the continuity of families of operators
  on the cylinder (`TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family`) asks for
  data defined and smooth for every value of the parameter. Near a given neck length the family
  agrees with the family read at the neck lengths `θ(μ)`, for a smooth `θ` which is the identity
  near that neck length and takes values above `4` (`TauCeti.smoothLowerTruncation`), and the
  latter family is smooth in `μ ∈ ℝ`.
* **Independence of the path.** Transport along the family from `a` to `b` agrees with transport
  along any other path of Floer data, cylindrical near the ends with the end Hamiltonians `H_∞`
  and `H_0`, that has the data of the members `a` and `b` at its endpoints
  (`detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_congr`, in the
  namespace `TauCeti.SymplecticForm`). This is the case `d = d' = 0` of the statement along paths
  of maps below.
* **Paths of maps.** A moduli space of the family varies the map as well as the neck length.
  Transport along the family and the maps `u + d(L, ·)`, for `d` of class `C³` on the neck lengths
  `L > 4` and vanishing for `|s| ≥ R_d`, agrees with transport along any other path of data and
  maps `u + d'(μ, ·)` with the same endpoints
  (`detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_fun_add_congr`, in
  the namespace `TauCeti.SymplecticForm`). Here the continuity in the neck length and the Fredholm
  property on `[[a, b]]` of the operators `D_{u + d(L, ·)}` are assumed, not derived. This is the
  invariance of transport on the cylinder under homotopies of data with fixed end Hamiltonians and
  paths of maps
  (`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_fun_add_congr`) applied
  to the family read at the neck lengths `θ(μ)`, which agrees with the family on the interval of
  transport (`TauCeti.detLineOrientationTransport_comp_map_eq_of_eqOn`).

* **Comparison with a continuation cylinder.** The continuation datum
  `TauCeti.Floer.continuationHomotopy H_∞ H_0`, with the structures
  `TauCeti.Floer.continuationAlmostComplex`, has the same end Hamiltonians, so the segment of data
  `S_L` from the member `L` to it (`TauCeti.Floer.pathAlmostComplex`,
  `TauCeti.Floer.pathHamiltonian`) transports orientations of the determinant line of `D_u` for
  the member `L` to orientations for the continuation datum. This comparison does not depend on
  the neck length: transport along the family from `a` to `b` followed by `S_b` is transport along
  `S_a`
  (`detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_pathAlmostComplex_comm`
  in the namespace `TauCeti.SymplecticForm`).
  This is the case `d = 0` of the comparison along paths of maps below, where the path of maps at
  the continuation datum is constant and transport along it is the identity.
* **The comparison along paths of maps.** The same holds when the operators of the family, of the
  continuation datum and of the segments are taken along maps `u + d(L, ·)`, for `d` of class `C³`
  on the neck lengths `L > 4` and vanishing for `|s| ≥ R_d`: transport along the family and the
  maps `u + d(L, ·)` followed by `S_b` is `S_a` followed by transport along the continuation datum
  and the same maps
  (`detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_fun_add_comm` in the
  namespace `TauCeti.SymplecticForm`). This is the square of transports between two paths of data
  and maps (`detLineOrientationTransport_floerSobolevOperator_fun_add_pathAlmostComplex_comm` in
  the namespace `TauCeti.SymplecticForm`) applied to the family read at the neck lengths `θ(μ)`,
  with the continuity and the Fredholm property along the four sides assumed.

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

open Set Filter Function
open scoped NNReal Manifold
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.SymplecticForm

open Floer

/-- Neck lengths `L ≥ c > 4` can be read through a smooth reparametrization of `ℝ` with values
above `4` which is the identity on `[c, ∞)`. -/
private theorem exists_contDiff_four_lt_and_eq_self {c : ℝ} (hc : 4 < c) :
    ∃ θ : ℝ → ℝ, (∀ {n : ℕ∞}, ContDiff ℝ n θ) ∧ (∀ μ, 4 < θ μ) ∧ ∀ μ, c ≤ μ → θ μ = μ :=
  ⟨smoothLowerTruncation ((4 + c) / 2) c, contDiff_smoothLowerTruncation _ _,
    fun μ ↦ (by linarith : (4 : ℝ) < (4 + c) / 2).trans_le
      (le_smoothLowerTruncation (by linarith) μ),
    fun _ hμ ↦ smoothLowerTruncation_of_right_le (by linarith) hμ⟩

/-- Read at the neck lengths `θ(μ)` of a smooth `θ` with values above `4`, a family of maps that is
`C³` on the neck lengths `L > 4` is `C³`. -/
private theorem contDiff_comp_reparam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ × (ℝ × ℝ) → E} (hd : ContDiffOn ℝ 3 d (Ioi 4 ×ˢ univ)) {θ : ℝ → ℝ}
    (hθ : ∀ {n : ℕ∞}, ContDiff ℝ n θ) (hθ4 : ∀ μ, 4 < θ μ) :
    ContDiff ℝ 3 fun p : ℝ × (ℝ × ℝ) ↦ d (θ p.1, p.2) :=
  hd.comp_contDiff (f := fun p : ℝ × (ℝ × ℝ) ↦ (θ p.1, p.2)) ((hθ.comp contDiff_fst).prodMk
    contDiff_snd) fun _ ↦ ⟨hθ4 _, mem_univ _⟩

section Data

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Read at the neck lengths `θ(μ)` of a smooth `θ` with values above `4`, the data of the capping
family are smooth in the parameter `μ`, the cylinder point and the target point: the almost
complex structures are `C¹`, and both components of the perturbation are `C²`. -/
private theorem contDiff_cappedCylinder_data {Hb : Puncture → ℝ → V → ℝ}
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((Ioi 4 ×ˢ univ) ×ˢ univ))
    {θ : ℝ → ℝ} (hθ : ∀ {n : ℕ∞}, ContDiff ℝ n θ) (hθ4 : ∀ μ, 4 < θ μ) :
    (ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × V ↦
      (J (θ p.1.1, p.1.2) p.2).toLinearMap.toContinuousLinearMap) ∧
    ∀ v : ℂ, ContDiff ℝ 2
      (uncurry fun p : ℝ × (ℝ × ℝ) ↦ cappedCylinderComponent Hb (θ p.1) v p.2) :=
  ⟨hJ.comp_contDiff (f := fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((θ p.1.1, p.1.2), p.2))
      ((hθ.comp contDiff_fst.fst).prodMk contDiff_fst.snd |>.prodMk contDiff_snd)
      fun _ ↦ ⟨⟨hθ4 _, mem_univ _⟩, mem_univ _⟩,
    fun v ↦ (contDiffOn_cappedCylinderComponent_family hHb hHbs v).comp_contDiff
      (f := fun p : (ℝ × (ℝ × ℝ)) × V ↦ (θ p.1.1, (p.1.2, p.2)))
      ((hθ.comp contDiff_fst.fst).prodMk (contDiff_fst.snd.prodMk contDiff_snd))
      fun _ ↦ ⟨hθ4 _, mem_univ _⟩⟩

/-- At a neck length `L > 4` the member of the capping family is cylindrical near the ends along
any map, with end data `(Jm L, Hb ∞)` at `-∞` and `(Jp L, Hb 0)` at `+∞`. -/
private theorem isCylindricalNearEnds_cappedCylinderComponent_of_four_lt
    {Hb : Puncture → ℝ → V → ℝ} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r))) {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((Ioi 4 ×ˢ univ) ×ˢ univ))
    {Jm Jp : ℝ → ℝ → V → AlmostComplexStructure V} {R : ℝ}
    (hJRp : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, R ≤ s → J (L, (s, t)) = Jp L t)
    (hJRm : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, s ≤ -R → J (L, (s, t)) = Jm L t) {L : ℝ} (hL : 4 < L)
    (u : ℝ × ℝ → V) :
    IsCylindricalNearEnds (fun w ↦ J (L, w)) (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) (Jm L) (Jp L) (Hb inf) (Hb zero) (max R 3) u :=
  isCylindricalNearEnds_cappedCylinderComponent (J := fun w ↦ J (L, w)) hHb hHbs hL
    (fun _ ↦ (hJ.comp_contDiff (f := fun p : (ℝ × ℝ) × V ↦ ((L, p.1), p.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
      fun _ ↦ ⟨⟨hL, mem_univ _⟩, mem_univ _⟩).contDiffAt) (hJRp L hL) (hJRm L hL)

end Data

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The linearized operators along the capping family are continuous in the neck length.** Let
`Hb r` be jointly `C²` Hamiltonians of period one in `t` on a finite-dimensional symplectic inner
product space `(V, ω)`, and let `J(L, z)` be almost complex structures on the cylinder, `C¹`
jointly in the neck length, the cylinder point and the target point on the neck lengths `L > 4`,
equal to `Jp L t` for `s ≥ R` and to `Jm L t` for `s ≤ -R`. Let `u` be a `C¹` map whose loops
converge uniformly to continuous loops `xm` at `-∞` and `xp` at `+∞`, with slice defects for
`Hb ∞` and `Hb 0` tending uniformly to zero there. Then the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized Floer operator of `J(L, ·)` and of the
datum of the pair of pants with Hamiltonians `Hb` capped at `1` along a neck of length `L` depends
continuously on `L > 4` in the operator norm. -/
theorem continuousOn_floerSobolevOperator_cappedCylinderComponent (ω : SymplecticForm V)
    {Hb : Puncture → ℝ → V → ℝ} (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((Ioi 4 ×ˢ univ) ×ˢ univ))
    {Jm Jp : ℝ → ℝ → V → AlmostComplexStructure V} {R : ℝ}
    (hJRp : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, R ≤ s → J (L, (s, t)) = Jp L t)
    (hJRm : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, s ≤ -R → J (L, (s, t)) = Jm L t)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {xm xp : ℝ → V} (hxm : Continuous xm)
    (hxp : Continuous xp)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb inf t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb zero t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ContinuousOn (fun L ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u) (Ioi 4) := by
  intro L hL
  -- Near `L` the family is the family read at the neck lengths `θ(μ)`, which is smooth in `μ ∈ ℝ`.
  obtain ⟨θ, hθ, hθ4, hθL⟩ := exists_contDiff_four_lt_and_eq_self
    (by linarith [mem_Ioi.1 hL] : (4 : ℝ) < (4 + L) / 2)
  obtain ⟨hJθ, hKθ⟩ := contDiff_cappedCylinder_data hHb hHbs hJ hθ hθ4
  have hfam := ω.continuousOn_floerSobolevOperator_family (P := univ)
    (J := fun p ↦ J (θ p.1, p.2))
    (Ks := fun p ↦ cappedCylinderComponent Hb (θ p.1) 1 p.2)
    (Kt := fun p ↦ cappedCylinderComponent Hb (θ p.1) Complex.I p.2)
    (Jm := fun μ ↦ Jm (θ μ)) (Jp := fun μ ↦ Jp (θ μ))
    (fun μ _ ↦ isCylindricalNearEnds_cappedCylinderComponent_of_four_lt hHb hHbs hJ hJRp hJRm
      (hθ4 μ) _)
    hJθ (hKθ 1) (hKθ Complex.I) hu hxm hxp huxm hδm huxp hδp
  refine ((hfam.continuousAt univ_mem).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Ici_mem_nhds (by linarith [mem_Ioi.1 hL] : (4 + L) / 2 < L)] with μ hμ
  simp only [hθL μ hμ]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Where a reparametrization `θ` of the neck lengths fixes every point of a set `S`, the operators
of the capping family along the maps `u + d(L, ·)` are, on `S`, those of the family and the maps
read at the neck lengths `θ(μ)`. -/
private theorem eqOn_floerSobolevOperator_cappedCylinderComponent_comp (ω : SymplecticForm F)
    (Hb : Puncture → ℝ → F → ℝ) (J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F) (u : ℝ × ℝ → F)
    (d : ℝ × (ℝ × ℝ) → F) {θ : ℝ → ℝ} {S : Set ℝ} (hθ : ∀ μ ∈ S, θ μ = μ) :
    EqOn (fun L ↦ ω.floerSobolevOperator 2
        (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
        (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I)
        fun w ↦ u w + d (L, w))
      (fun μ ↦ ω.floerSobolevOperator 2
        (fun w y ↦ (J (θ μ, w) y).toLinearMap.toContinuousLinearMap)
        (cappedCylinderComponent Hb (θ μ) 1) (cappedCylinderComponent Hb (θ μ) Complex.I)
        fun w ↦ u w + d (θ μ, w)) S :=
  fun μ hμ ↦ by simp only [hθ μ hμ]

/-- **Orientation transport along the capping family and paths of maps depends only on the
endpoints.** Let `F`, `ω`, the Hamiltonians `Hb`, the nondegenerate orbits `xm` and `xp`, the
almost complex structures `J(L, z)` of the capping family and the map `u` be as in
`detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_congr`. Let `d(L, z)` be
`C³` jointly in the neck length and the cylinder point on the neck lengths `L > 4` and vanish for
`|s| ≥ R_d`, so that the maps `u + d(L, ·)` agree with `u` near the ends; they need not solve the
Floer equation. Let `μ ↦ (J'_μ, K'_{s,μ}, K'_{t,μ})` be a path of Floer data, jointly `C¹` in the
parameter, the point of the cylinder and the target point (with `C²` Hamiltonians), with
`ω`-compatible almost complex structures, and let `d'` be `C³` and vanish for `|s| ≥ R_d`; for
`μ ∈ [[a, b]]` the data at `μ` are cylindrical near the ends with the end Hamiltonians `Hb ∞` and
`Hb 0` along the map `u + d'(μ, ·)`. Suppose `a, b > 4`, that the operators `D_{u + d(L, ·)}` of the
capping family and the operators `D_{u + d'(μ, ·)}` of the path are continuous and Fredholm on
`[[a, b]]`, and that at `μ = a` and at `μ = b` the path has the data and the maps of the members `a`
and `b` of the capping family. Then transporting an orientation of the determinant line of
`D_{u + d(a, ·)}` for the member `a` to the member `b` along the capping family and the maps
`u + d(L, ·)`, and along the path, gives the same orientation of the determinant line at `b`, once
the determinant lines of the equal operators at `a` and at `b` are identified by
`LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_fun_add_congr
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Hb : Puncture → ℝ → F → ℝ}
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r)))
    (hHinf : ContDiff ℝ 3 (uncurry (Hb inf))) (hHzero : ContDiff ℝ 3 (uncurry (Hb zero)))
    {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension (Hb inf)))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (Hb zero))) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hb inf t) (xm t)) t)
    (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb inf) hXm 0 1)
      (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hb zero t) (xp t)) t)
    (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb zero) hXp 0 1)
      (xp 0))
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((Ioi 4 ×ˢ univ) ×ˢ univ))
    (hJc : ∀ L ∈ Ioi (4 : ℝ), ∀ z y, ω.Compatible (J (L, z) y))
    {Jm Jp : ℝ → ℝ → F → AlmostComplexStructure F} {R : ℝ}
    (hJRp : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, R ≤ s → J (L, (s, t)) = Jp L t)
    (hJRm : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, s ≤ -R → J (L, (s, t)) = Jm L t)
    {J' : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks' Kt' : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm' Jp' : ℝ → ℝ → F → AlmostComplexStructure F} {R' Rd : ℝ} {u : ℝ × ℝ → F}
    {d d' : ℝ × (ℝ × ℝ) → F} {a b : ℝ} (ha : 4 < a) (hb : 4 < b)
    (hcyl' : ∀ μ ∈ uIcc a b, IsCylindricalNearEnds (fun w ↦ J' (μ, w)) (fun w ↦ Ks' (μ, w))
      (fun w ↦ Kt' (μ, w)) (Jm' μ) (Jp' μ) (Hb inf) (Hb zero) R' fun w ↦ u w + d' (μ, w))
    (hJ' : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs' : ContDiff ℝ 2 (uncurry Ks')) (hKt' : ContDiff ℝ 2 (uncurry Kt'))
    (hJc' : ∀ p y, ω.Compatible (J' p y)) (hu : ContDiff ℝ 1 u)
    (hd : ContDiffOn ℝ 3 d (Ioi 4 ×ˢ univ)) (hd' : ContDiff ℝ 3 d')
    (hd₀ : ∀ L ∈ Ioi (4 : ℝ), ∀ w : ℝ × ℝ, Rd ≤ |w.1| → d (L, w) = 0)
    (hd₀' : ∀ μ (w : ℝ × ℝ), Rd ≤ |w.1| → d' (μ, w) = 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb inf t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb zero t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hJa : ∀ w, J (a, w) = J' (a, w))
    (hKsa : cappedCylinderComponent Hb a 1 = fun w ↦ Ks' (a, w))
    (hKta : cappedCylinderComponent Hb a Complex.I = fun w ↦ Kt' (a, w))
    (hda : ∀ w, d (a, w) = d' (a, w))
    (hJb : ∀ w, J (b, w) = J' (b, w))
    (hKsb : cappedCylinderComponent Hb b 1 = fun w ↦ Ks' (b, w))
    (hKtb : cappedCylinderComponent Hb b Complex.I = fun w ↦ Kt' (b, w))
    (hdb : ∀ w, d (b, w) = d' (b, w))
    (hT : ContinuousOn (fun L ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I)
      fun w ↦ u w + d (L, w)) (uIcc a b))
    (hF : ∀ L ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I)
      fun w ↦ u w + d (L, w)).IsFredholm)
    (hT' : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J' (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks' (μ, w))
      (fun w ↦ Kt' (μ, w)) fun w ↦ u w + d' (μ, w)) (uIcc a b))
    (hF' : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J' (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks' (μ, w))
      (fun w ↦ Kt' (μ, w)) fun w ↦ u w + d' (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT' hF' ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a b hT hF := by
  -- The capping family and the maps read at the neck lengths `θ(μ)` are smooth in `μ ∈ ℝ` and are
  -- the capping family and the maps themselves on `[[a, b]]`.
  obtain ⟨θ, hθ, hθ4, hθab⟩ := exists_contDiff_four_lt_and_eq_self (lt_min ha hb)
  have hθ' : ∀ μ ∈ uIcc a b, θ μ = μ := fun μ hμ ↦ hθab μ hμ.1
  obtain ⟨hJθ, hKθ⟩ := contDiff_cappedCylinder_data hHb hHbs hJ hθ hθ4
  have hdθ := contDiff_comp_reparam hd hθ hθ4
  have hθa := hθ' a left_mem_uIcc
  have hθb := hθ' b right_mem_uIcc
  have heq := eqOn_floerSobolevOperator_cappedCylinderComponent_comp ω Hb J u d hθ'
  exact detLineOrientationTransport_comp_map_eq_of_eqOn heq (eqOn_refl _ _) hT hF hT' hF' _ _
    (detLineOrientationTransport_floerSobolevOperator_fun_add_congr ω hω
    (J₁ := fun p ↦ J (θ p.1, p.2))
    (Ks₁ := fun p ↦ cappedCylinderComponent Hb (θ p.1) 1 p.2)
    (Kt₁ := fun p ↦ cappedCylinderComponent Hb (θ p.1) Complex.I p.2)
    (Jm₁ := fun μ ↦ Jm (θ μ)) (Jp₁ := fun μ ↦ Jp (θ μ)) (d₁ := fun p ↦ d (θ p.1, p.2))
    (fun μ _ ↦ isCylindricalNearEnds_cappedCylinderComponent_of_four_lt hHb hHbs hJ hJRp hJRm
      (hθ4 μ) _)
    hcyl' hJθ hJ' (hKθ 1) (hKθ Complex.I) hKs' hKt' (fun p y ↦ hJc _ (hθ4 p.1) _ y) hJc' hu
    hdθ hd' (fun μ w hw ↦ hd₀ _ (hθ4 μ) w hw) hd₀' hXm hHinf (hHb inf) hxm hxmper hndm huxm hδm
    hXp hHzero (hHb zero) hxp hxpper hndp huxp hδp (fun w ↦ by simp only [hθa, hJa])
    (fun w ↦ by simp only [hθa, hKsa]) (fun w ↦ by simp only [hθa, hKta])
    (fun w ↦ by simp only [hθa, hda]) (fun w ↦ by simp only [hθb, hJb])
    (fun w ↦ by simp only [hθb, hKsb]) (fun w ↦ by simp only [hθb, hKtb])
    (fun w ↦ by simp only [hθb, hdb]) (hT.congr heq.symm)
    (fun μ hμ ↦ by simpa only [hθ' μ hμ] using hF μ hμ) hT' hF')

/-- **Orientation transport along the capping family depends only on the endpoints.** Let `F` be
a finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, let
`Hb r` be jointly `C²` Hamiltonians of period one in `t`, with `Hb 0` and `Hb ∞` jointly `C³` and
their suspended vector fields globally Lipschitz, and let `xm` and `xp` be one-periodic orbits of
`Hb ∞` and `Hb 0` starting at nondegenerate fixed points of the time-one maps. Let `J(L, z)` be
`ω`-compatible almost complex structures on the cylinder for `L > 4`, `C¹` jointly in the neck
length, the cylinder point and the target point there, equal to `Jp L t` for `s ≥ R` and to
`Jm L t` for `s ≤ -R`. Let `u` be a `C¹` map whose loops converge uniformly to `xm` at `-∞` and to
`xp` at `+∞`, with slice defects tending uniformly to zero at the corresponding ends.

Let `μ ↦ (J'_μ, K'_{s,μ}, K'_{t,μ})` be a path of Floer data, jointly `C¹` in the parameter, the
point of the cylinder and the target point (with `C²` Hamiltonians), with `ω`-compatible almost
complex structures, cylindrical near the ends with the end Hamiltonians `Hb ∞` and `Hb 0` for
`μ ∈ [[a, b]]`, whose operators `D_u` are continuous in `μ` and Fredholm on `[[a, b]]`. Suppose
`a, b > 4` and that at `μ = a` and at `μ = b` the path has the data of the members `a` and `b` of
the capping family. Then transporting an orientation of the determinant line of `D_u` for the
member `a` to the member `b` along the capping family, and along the path, gives the same
orientation of the determinant line of `D_u` for the member `b`, once the determinant lines of
the equal operators at `a` and at `b` are identified by `LinearMap.detLineCongrOfEq`. The
continuity and the Fredholm property along the capping family are
`continuousOn_floerSobolevOperator_cappedCylinderComponent` and
`isFredholm_floerSobolevOperator_cappedCylinderComponent`. -/
theorem detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_congr
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Hb : Puncture → ℝ → F → ℝ}
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r)))
    (hHinf : ContDiff ℝ 3 (uncurry (Hb inf))) (hHzero : ContDiff ℝ 3 (uncurry (Hb zero)))
    {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension (Hb inf)))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (Hb zero))) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hb inf t) (xm t)) t)
    (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb inf) hXm 0 1)
      (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hb zero t) (xp t)) t)
    (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb zero) hXp 0 1)
      (xp 0))
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((Ioi 4 ×ˢ univ) ×ˢ univ))
    (hJc : ∀ L ∈ Ioi (4 : ℝ), ∀ z y, ω.Compatible (J (L, z) y))
    {Jm Jp : ℝ → ℝ → F → AlmostComplexStructure F} {R : ℝ}
    (hJRp : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, R ≤ s → J (L, (s, t)) = Jp L t)
    (hJRm : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, s ≤ -R → J (L, (s, t)) = Jm L t)
    {J' : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks' Kt' : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm' Jp' : ℝ → ℝ → F → AlmostComplexStructure F} {R' : ℝ} {u : ℝ × ℝ → F} {a b : ℝ}
    (ha : 4 < a) (hb : 4 < b)
    (hcyl' : ∀ μ ∈ uIcc a b, IsCylindricalNearEnds (fun w ↦ J' (μ, w)) (fun w ↦ Ks' (μ, w))
      (fun w ↦ Kt' (μ, w)) (Jm' μ) (Jp' μ) (Hb inf) (Hb zero) R' u)
    (hJ' : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs' : ContDiff ℝ 2 (uncurry Ks')) (hKt' : ContDiff ℝ 2 (uncurry Kt'))
    (hJc' : ∀ p y, ω.Compatible (J' p y)) (hu : ContDiff ℝ 1 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb inf t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb zero t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hJa : ∀ w, J (a, w) = J' (a, w))
    (hKsa : cappedCylinderComponent Hb a 1 = fun w ↦ Ks' (a, w))
    (hKta : cappedCylinderComponent Hb a Complex.I = fun w ↦ Kt' (a, w))
    (hJb : ∀ w, J (b, w) = J' (b, w))
    (hKsb : cappedCylinderComponent Hb b 1 = fun w ↦ Ks' (b, w))
    (hKtb : cappedCylinderComponent Hb b Complex.I = fun w ↦ Kt' (b, w))
    (hT' : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J' (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks' (μ, w))
      (fun w ↦ Kt' (μ, w)) u) (uIcc a b))
    (hF' : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J' (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks' (μ, w))
      (fun w ↦ Kt' (μ, w)) u).IsFredholm) :
    detLineOrientationTransport a b hT' hF' ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b
          (by
            -- `continuousOn_floerSobolevOperator_cappedCylinderComponent` is stated over a real
            -- inner product space: give `F` the real inner product underlying its complex one.
            let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
            exact (ω.continuousOn_floerSobolevOperator_cappedCylinderComponent hHb hHbs hJ hJRp
              hJRm hu (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt)
              (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) huxm hδm huxp
              hδp).mono fun _ hL ↦ lt_min ha hb |>.trans_le hL.1)
          (fun L hL ↦ ω.isFredholm_floerSobolevOperator_cappedCylinderComponent
            (J := fun w ↦ J (L, w)) hω hHb hHbs hHinf hHzero (lt_min ha hb |>.trans_le hL.1) hXm
            hXp hxm hxmper hndm hxp hxpper hndp
            (hJ.comp_contDiff (f := fun p : (ℝ × ℝ) × F ↦ ((L, p.1), p.2))
              ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
              fun _ ↦ ⟨⟨lt_min ha hb |>.trans_le hL.1, mem_univ _⟩, mem_univ _⟩)
            (hJc L (lt_min ha hb |>.trans_le hL.1)) (hJRp L (lt_min ha hb |>.trans_le hL.1))
            (hJRm L (lt_min ha hb |>.trans_le hL.1)) hu huxm hδm huxp hδp) := by
  -- This is the case `d = d' = 0` of the statement along paths of maps. The `rfl` arguments, and
  -- passing `hcyl'`, `hT'`, `hF'` and the statement's own proofs (the two `_` slots) unchanged,
  -- rely on `(0 : ℝ × (ℝ × ℝ) → F) (μ, w)` reducing definitionally to `0`
  -- (the content of `Pi.zero_apply`), so `v w + 0` and `v w + (0 : _ → F) (μ, w)` agree.
  obtain ⟨v, rfl⟩ : ∃ v : ℝ × ℝ → F, u = fun w ↦ v w + 0 := ⟨u, by simp only [add_zero]⟩
  exact detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_fun_add_congr ω
    hω hHb hHbs hHinf hHzero hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm (Rd := 0)
    (d := 0) (d' := 0) ha hb hcyl' hJ' hKs' hKt' hJc' (by simpa only [add_zero] using hu)
    contDiffOn_const contDiff_const (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (by simpa only [add_zero] using huxm) (by simpa only [add_zero] using hδm)
    (by simpa only [add_zero] using huxp) (by simpa only [add_zero] using hδp) hJa hKsa hKta
    (fun _ ↦ rfl) hJb hKsb hKtb (fun _ ↦ rfl) _ _ hT' hF'

/-- Where a reparametrization `θ` of the neck lengths with values above `4` fixes `L`, the segment
of data from the member `L` of the capping family to the continuation datum, along the map
`u + d(L, ·)`, is the segment from the member `θ L` to the continuation datum read as a constant
family, along the map `u + d(θ L, ·)`. -/
private theorem eqOn_floerSobolevOperator_pathAlmostComplex_cappedCylinderComponent
    (ω : SymplecticForm F) {Hb : Puncture → ℝ → F → ℝ}
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F}
    (hJc : ∀ L ∈ Ioi (4 : ℝ), ∀ z y, ω.Compatible (J (L, z) y))
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {Jm' Jp' : ℝ → F → AlmostComplexStructure F} {hJmt : ∀ t x, ω.Tames (Jm' t x)}
    {hJpt : ∀ t x, ω.Tames (Jp' t x)} (hJmc' : ∀ t x, ω.Compatible (Jm' t x))
    (hJpc' : ∀ t x, ω.Compatible (Jp' t x)) (u : ℝ × ℝ → F) (d : ℝ × (ℝ × ℝ) → F) {θ : ℝ → ℝ}
    (hθ4 : ∀ μ, 4 < θ μ) {L : ℝ} (hL : θ L = L) :
    EqOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (L, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt)
        (fun w y ↦ (hJc L (hL ▸ hθ4 L) w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb L 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb L Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) fun w ↦ u w + d (L, w))
    (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (θ L, w))
        (J' := fun w ↦ continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt (L, w).2)
        (fun w y ↦ (hJc (θ L) (hθ4 L) w y).tames)
        (fun _ _ ↦ (compatible_continuationAlmostComplex h₀ (hJmc' _ _) (hJpc' _ _)).tames)
        (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (fun w ↦ cappedCylinderComponent Hb (θ L) 1 w) (fun _ _ ↦ 0)
        (σ, w))
      (fun w ↦ pathHamiltonian (fun w ↦ cappedCylinderComponent Hb (θ L) Complex.I w)
        (fun w ↦ continuationHomotopy (Hb inf) (Hb zero) (L, w).2) (σ, w))
      fun w ↦ u w + d (θ L, w)) (uIcc 0 1) :=
  fun σ _ ↦ by simp only [hL]

/-- **The comparison of the capping family with a continuation cylinder along paths of maps.** Let
`F`, `ω`, the Hamiltonians `Hb`, the nondegenerate orbits `xm` and `xp`, the almost complex
structures `J(L, z)` of the capping family and the map `u` be as in
`detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_congr`. Let `J₀` be
compatible with `ω`, and let `J'₋` and `J'₊` be `C¹` families of `ω`-compatible almost complex
structures, so that the continuation datum `TauCeti.Floer.continuationHomotopy (Hb ∞) (Hb 0)` with
the structures `TauCeti.Floer.continuationAlmostComplex h₀ J'₋ J'₊` has the end Hamiltonians of
the capping family. For a neck length `L > 4`, let `S_L` be the segment of data from the member
`L` of the capping family to the continuation datum (`TauCeti.Floer.pathAlmostComplex` relative to
`J₀`, `TauCeti.Floer.pathHamiltonian`), with parameter `σ ∈ [0, 1]`. Let `d(L, z)` be `C³` jointly
in the neck length and the cylinder point on the neck lengths `L > 4` and vanish for `|s| ≥ R_d`,
so that the maps `u + d(L, ·)` agree with `u` near the ends; they need not solve the Floer
equation. Take the operators of the member `L`, of the continuation datum and of `S_L` along the
map `u + d(L, ·)`.

For `a, b > 4`, transporting an orientation of the determinant line of `D_{u + d(a, ·)}` for the
member `a` along the capping family and the maps `u + d(L, ·)` to the member `b`, and then along
`S_b`, gives the same orientation for the continuation datum along `u + d(b, ·)` as transporting it
along `S_a` and then along the continuation datum and the maps `u + d(L, ·)`, once the determinant
lines of the equal operators at the ends of the segments are identified by
`LinearMap.detLineCongrOfEq`. So comparing orientations for the members of the capping family with
orientations for the continuation datum through the segments `S_L` is compatible with transport
along the paths of neck lengths and maps that the moduli spaces of the family vary. The continuity
and the Fredholm property along the capping family, the continuation datum and the two segments,
along the maps `u + d(L, ·)`, are assumed. -/
theorem detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_fun_add_comm
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Hb : Puncture → ℝ → F → ℝ}
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r)))
    (hHinf : ContDiff ℝ 3 (uncurry (Hb inf))) (hHzero : ContDiff ℝ 3 (uncurry (Hb zero)))
    {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension (Hb inf)))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (Hb zero))) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hb inf t) (xm t)) t)
    (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb inf) hXm 0 1)
      (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hb zero t) (xp t)) t)
    (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb zero) hXp 0 1)
      (xp 0))
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((Ioi 4 ×ˢ univ) ×ˢ univ))
    (hJc : ∀ L ∈ Ioi (4 : ℝ), ∀ z y, ω.Compatible (J (L, z) y))
    {Jm Jp : ℝ → ℝ → F → AlmostComplexStructure F} {R : ℝ}
    (hJRp : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, R ≤ s → J (L, (s, t)) = Jp L t)
    (hJRm : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, s ≤ -R → J (L, (s, t)) = Jm L t)
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {Jm' Jp' : ℝ → F → AlmostComplexStructure F} {hJmt : ∀ t x, ω.Tames (Jm' t x)}
    {hJpt : ∀ t x, ω.Tames (Jp' t x)}
    (hJm' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmc' : ∀ t x, ω.Compatible (Jm' t x)) (hJpc' : ∀ t x, ω.Compatible (Jp' t x))
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u) {d : ℝ × (ℝ × ℝ) → F} {Rd : ℝ}
    (hd : ContDiffOn ℝ 3 d (Ioi 4 ×ˢ univ))
    (hd₀ : ∀ L ∈ Ioi (4 : ℝ), ∀ w : ℝ × ℝ, Rd ≤ |w.1| → d (L, w) = 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb inf t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb zero t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {a b : ℝ} (ha : 4 < a) (hb : 4 < b)
    (hT : ContinuousOn (fun L ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I)
      fun w ↦ u w + d (L, w)) (uIcc a b))
    (hF : ∀ L ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I)
      fun w ↦ u w + d (L, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun L ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt w y).toLinearMap
        |>.toContinuousLinearMap) (fun _ _ ↦ 0) (continuationHomotopy (Hb inf) (Hb zero))
      fun w ↦ u w + d (L, w)) (uIcc a b))
    (hF₂ : ∀ L ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt w y).toLinearMap
        |>.toContinuousLinearMap) (fun _ _ ↦ 0) (continuationHomotopy (Hb inf) (Hb zero))
      fun w ↦ u w + d (L, w)).IsFredholm)
    (hSa : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (a, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc a ha w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) fun w ↦ u w + d (a, w)) (uIcc 0 1))
    (hFSa : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (a, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc a ha w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) fun w ↦ u w + d (a, w)).IsFredholm)
    (hSb : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (b, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc b hb w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) fun w ↦ u w + d (b, w)) (uIcc 0 1))
    (hFSb : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (b, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc b hb w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) fun w ↦ u w + d (b, w)).IsFredholm)
    (o) :
    detLineOrientationTransport 0 1 hSb hFSb (Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]))
        (detLineOrientationTransport a b hT hF o)) =
      Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [pathAlmostComplex_one, pathHamiltonian_one]))
        (detLineOrientationTransport a b hT₂ hF₂ (Module.Ray.map (LinearMap.detLineCongrOfEq
          (by simp only [pathAlmostComplex_one, pathHamiltonian_one]))
          (detLineOrientationTransport 0 1 hSa hFSa (Module.Ray.map (LinearMap.detLineCongrOfEq
            (by simp only [pathAlmostComplex_zero, pathHamiltonian_zero])) o)))) := by
  -- The capping family and the maps read at the neck lengths `θ(μ)` are smooth in `μ ∈ ℝ` and are
  -- the capping family and the maps themselves on `[[a, b]]`.
  obtain ⟨θ, hθ, hθ4, hθab⟩ := exists_contDiff_four_lt_and_eq_self (lt_min ha hb)
  have hθ' : ∀ μ ∈ uIcc a b, θ μ = μ := fun μ hμ ↦ hθab μ hμ.1
  obtain ⟨hJθ, hKθ⟩ := contDiff_cappedCylinder_data hHb hHbs hJ hθ hθ4
  have hdθ := contDiff_comp_reparam hd hθ hθ4
  have hθa := hθ' a left_mem_uIcc
  have hθb := hθ' b right_mem_uIcc
  have heq := eqOn_floerSobolevOperator_cappedCylinderComponent_comp ω Hb J u d hθ'
  have heq₂ : EqOn (fun L ↦ ω.floerSobolevOperator 2
        (fun w y ↦ (continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt w y).toLinearMap
          |>.toContinuousLinearMap) (fun _ _ ↦ 0) (continuationHomotopy (Hb inf) (Hb zero))
        fun w ↦ u w + d (L, w))
      (fun μ ↦ ω.floerSobolevOperator 2
        (fun w y ↦ (continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt w y).toLinearMap
          |>.toContinuousLinearMap) (fun _ _ ↦ 0) (continuationHomotopy (Hb inf) (Hb zero))
        fun w ↦ u w + d (θ μ, w)) (uIcc a b) := fun μ hμ ↦ by simp only [hθ' μ hμ]
  -- The segments from the members `a` and `b` of the family read at `θ` are `S_a` and `S_b`.
  have hS (L : ℝ) (hL : θ L = L) :=
    eqOn_floerSobolevOperator_pathAlmostComplex_cappedCylinderComponent ω (Hb := Hb) hJc h₀
      (hJmt := hJmt) (hJpt := hJpt) hJmc' hJpc' u d hθ4 hL
  -- The square of data and maps between the family read at `θ` and the continuation datum.
  have key := fun o ↦
    ω.detLineOrientationTransport_floerSobolevOperator_fun_add_pathAlmostComplex_comm hω h₀
    (J₁ := fun p ↦ J (θ p.1, p.2)) (Ks₁ := fun p ↦ cappedCylinderComponent Hb (θ p.1) 1 p.2)
    (Kt₁ := fun p ↦ cappedCylinderComponent Hb (θ p.1) Complex.I p.2)
    (J₂ := fun p ↦ continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt p.2) (Ks₂ := fun _ _ ↦ 0)
    (Kt₂ := fun p ↦ continuationHomotopy (Hb inf) (Hb zero) p.2)
    (Jm₁ := fun μ ↦ Jm (θ μ)) (Jp₁ := fun μ ↦ Jp (θ μ)) (Jm₂ := fun _ ↦ Jm') (Jp₂ := fun _ ↦ Jp')
    (d := fun p ↦ d (θ p.1, p.2))
    (fun μ _ ↦ isCylindricalNearEnds_cappedCylinderComponent_of_four_lt hHb hHbs hJ hJRp hJRm
      (hθ4 μ) _)
    (fun _ _ ↦ isCylindricalNearEnds_continuationHomotopy h₀ hJm' hJp' (hHbs inf) (hHbs zero) _)
    hJθ ((contDiff_continuationAlmostComplex h₀ hJm' hJp').comp
      (contDiff_fst.snd.prodMk contDiff_snd))
    (hKθ 1) (hKθ Complex.I) contDiff_const
    ((contDiff_uncurry_continuationHomotopy (hHbs inf) (hHbs zero)).comp
      (contDiff_fst.snd.prodMk contDiff_snd))
    (fun p y ↦ hJc _ (hθ4 p.1) _ y)
    (fun _ _ ↦ compatible_continuationAlmostComplex h₀ (hJmc' _ _) (hJpc' _ _)) hu hdθ
    (fun μ w hw ↦ hd₀ _ (hθ4 μ) w hw) hXm hHinf (hHb inf) hxm hxmper hndm huxm hδm hXp hHzero
    (hHb zero) hxp hxpper hndp huxp hδp
    (hT.congr heq.symm) (fun μ hμ ↦ by simpa only [hθ' μ hμ] using hF μ hμ)
    (hT₂.congr heq₂.symm) (fun μ hμ ↦ by simpa only [hθ' μ hμ] using hF₂ μ hμ)
    (by simpa only [hθa] using hSa) (fun σ hσ ↦ by simpa only [hθa] using hFSa σ hσ)
    (by simpa only [hθb] using hSb) (fun σ hσ ↦ by simpa only [hθb] using hFSb σ hσ) o
  -- Read the sides of the square through the family, the continuation datum and `S_a`, `S_b`.
  exact detLineOrientationTransport_comm_of_eqOn heq heq₂ (hS a hθa) (hS b hθb) hT hF hT₂ hF₂ hSa
    hFSa hSb hFSb (by simp only [pathAlmostComplex_zero, pathHamiltonian_zero])
    (by simp only [pathAlmostComplex_one, pathHamiltonian_one])
    (by simp only [pathAlmostComplex_zero, pathHamiltonian_zero])
    (by simp only [pathAlmostComplex_one, pathHamiltonian_one]) key o

/-- **The comparison of the capping family with a continuation cylinder does not depend on the
neck length.** Let `F`, `ω`, the Hamiltonians `Hb`, the nondegenerate orbits `xm` and `xp`, the
almost complex structures `J(L, z)` of the capping family and the map `u` be as in
`detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_congr`. Let `J₀` be
compatible with `ω`, and let `J'₋` and `J'₊` be `C¹` families of `ω`-compatible almost complex
structures, so that the continuation datum `TauCeti.Floer.continuationHomotopy (Hb ∞) (Hb 0)` with
the structures `TauCeti.Floer.continuationAlmostComplex h₀ J'₋ J'₊` has the end Hamiltonians of
the capping family. For a neck length `L > 4`, let `S_L` be the segment of data from the member
`L` of the capping family to the continuation datum (`TauCeti.Floer.pathAlmostComplex` relative to
`J₀`, `TauCeti.Floer.pathHamiltonian`), with parameter `σ ∈ [0, 1]`.

Transport along `S_L` identifies orientations of the determinant line of `D_u` for the member `L`
with orientations of the determinant line of `D_u` for the continuation datum. For `a, b > 4`,
transporting an orientation for the member `a` along the capping family to the member `b` and then
along `S_b` gives the same orientation for the continuation datum as transporting it along `S_a`,
once the determinant lines of the equal operators at the ends of the segments are identified by
`LinearMap.detLineCongrOfEq`. So the orientations of the determinant lines of the members of the
capping family that correspond to one orientation for the continuation datum are transported into
each other along the family. The continuity and the Fredholm property along the capping family
and along the two segments are assumed; they hold by
`continuousOn_floerSobolevOperator_cappedCylinderComponent`,
`isFredholm_floerSobolevOperator_cappedCylinderComponent`,
`TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family` and
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem
    detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_pathAlmostComplex_comm
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Hb : Puncture → ℝ → F → ℝ}
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 2 (uncurry (Hb r)))
    (hHinf : ContDiff ℝ 3 (uncurry (Hb inf))) (hHzero : ContDiff ℝ 3 (uncurry (Hb zero)))
    {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension (Hb inf)))
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (Hb zero))) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hb inf t) (xm t)) t)
    (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb inf) hXm 0 1)
      (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hb zero t) (xp t)) t)
    (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (Hb zero) hXp 0 1)
      (xp 0))
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((Ioi 4 ×ˢ univ) ×ˢ univ))
    (hJc : ∀ L ∈ Ioi (4 : ℝ), ∀ z y, ω.Compatible (J (L, z) y))
    {Jm Jp : ℝ → ℝ → F → AlmostComplexStructure F} {R : ℝ}
    (hJRp : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, R ≤ s → J (L, (s, t)) = Jp L t)
    (hJRm : ∀ L ∈ Ioi (4 : ℝ), ∀ s t, s ≤ -R → J (L, (s, t)) = Jm L t)
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {Jm' Jp' : ℝ → F → AlmostComplexStructure F} {hJmt : ∀ t x, ω.Tames (Jm' t x)}
    {hJpt : ∀ t x, ω.Tames (Jp' t x)}
    (hJm' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmc' : ∀ t x, ω.Compatible (Jm' t x)) (hJpc' : ∀ t x, ω.Compatible (Jp' t x))
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb inf t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hb zero t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {a b : ℝ} (ha : 4 < a) (hb : 4 < b)
    (hT : ContinuousOn (fun L ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u) (uIcc a b))
    (hF : ∀ L ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J (L, w) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u).IsFredholm)
    (hSa : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (a, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc a ha w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) u) (uIcc 0 1))
    (hFSa : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (a, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc a ha w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb a Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) u).IsFredholm)
    (hSb : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (b, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc b hb w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) u) (uIcc 0 1))
    (hFSb : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (pathAlmostComplex h₀ (J := fun w ↦ J (b, w))
        (J' := continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt) (fun w y ↦ (hJc b hb w y).tames)
        (tames_continuationAlmostComplex h₀) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b 1) (fun _ _ ↦ 0) (σ, w))
      (fun w ↦ pathHamiltonian (cappedCylinderComponent Hb b Complex.I)
        (continuationHomotopy (Hb inf) (Hb zero)) (σ, w)) u).IsFredholm) (o) :
    detLineOrientationTransport 0 1 hSb hFSb (Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]))
        (detLineOrientationTransport a b hT hF o)) =
      Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [pathAlmostComplex_one, pathHamiltonian_one]))
        (detLineOrientationTransport 0 1 hSa hFSa (Module.Ray.map (LinearMap.detLineCongrOfEq
          (by simp only [pathAlmostComplex_zero, pathHamiltonian_zero])) o)) := by
  -- The continuation datum along the constant path of maps `u`.
  have hT₂ := continuousOn_const (s := uIcc a b) (c := ω.floerSobolevOperator 2
    (fun w y ↦ (continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt w y).toLinearMap
      |>.toContinuousLinearMap) (fun _ _ ↦ 0) (continuationHomotopy (Hb inf) (Hb zero)) u)
  have hF₂ := isFredholm_floerSobolevOperator_continuationHomotopy ω hω h₀ (hJmt := hJmt)
    (hJpt := hJpt) hJm' hJp' hJmc' hJpc' hXm hHinf (hHb inf) hXp hHzero (hHb zero) hxm hxmper
    hndm hxp hxpper hndp hu huxm hδm huxp hδp
  -- This is the case `d = 0` of the statement along paths of maps. Passing `hT`, `hF`, `hT₂`,
  -- `hF₂` and the segments unchanged relies on `(0 : ℝ × (ℝ × ℝ) → F) (L, w)` reducing
  -- definitionally to `0` (the content of `Pi.zero_apply`), so `v w + 0` and
  -- `v w + (0 : _ → F) (L, w)` agree.
  obtain ⟨v, rfl⟩ : ∃ v : ℝ × ℝ → F, u = fun w ↦ v w + 0 := ⟨u, by simp only [add_zero]⟩
  have hsq := detLineOrientationTransport_floerSobolevOperator_cappedCylinderComponent_fun_add_comm
    ω hω hHb hHbs hHinf hHzero hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm h₀ hJm'
    hJp' hJmc' hJpc' (by simpa only [add_zero] using hu) (d := 0) (Rd := 0) contDiffOn_const
    (fun _ _ _ _ ↦ rfl) (by simpa only [add_zero] using huxm) (by simpa only [add_zero] using hδm)
    (by simpa only [add_zero] using huxp) (by simpa only [add_zero] using hδp) ha hb hT hF hT₂
    (fun _ _ ↦ hF₂) hSa hFSa hSb hFSb o
  -- Transport along the constant continuation datum is the identity.
  rw [detLineOrientationTransport_eq_map_of_forall_eq hT₂ (fun _ _ ↦ hF₂) (fun _ _ ↦ rfl)] at hsq
  simpa only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq] using hsq

end TauCeti.SymplecticForm
