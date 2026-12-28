/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.Fredholm.LevelSet.Compact
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Regular.Sobolev
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.ZeroSet.Puncture
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Charts of the moduli spaces of Floer pairs of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a perturbation `K`
which is `H_q(t) dt` far out on every end `q`, and almost complex structures `J(z, x)` on a
symplectic vector space `(V, ω)`. Consider the solutions `u : S → V` of the Floer equation
`(du - X_K)^{0,1} = 0` with values in a compact set `B`, energy at most `E`, and fixed actions `a_q`
at the ends (`TauCeti.SymplecticForm.floerPairsOfPants`). They form a subspace of `C(S, V)` with the
compact-open topology, the moduli space `TauCeti.SymplecticForm.floerPairsOfPantsSpace`. The pair of
pants has no automorphisms preserving its ends, so nothing is divided out. It is the analogue, for a
vector space and with prescribed actions, of the space `TauCeti.SmoothTwoForm.floerPairOfPantsSpace`
of the solutions in a symplectic manifold with prescribed loops at the ends.

This file shows that the moduli space is locally Euclidean at its regular points. Let `v` be a
solution in the interior of `B`, more precisely in a compact set of which `B` is a neighbourhood,
whose linearized operator `D_v : W^{1,p}_0(S, V) → Lᵖ(S, V)`, `2 < p < ∞`, for the cylindrical
metric of `S`, is Fredholm of index `n` and onto. Then a neighbourhood of `v` in the moduli space is
homeomorphic to an open subset of `ℝⁿ`. If this holds at every solution, with the same `n`, then the
moduli space, which is Hausdorff and second countable, is a topological manifold of dimension `n`.
The one-dimensional moduli spaces are the ones used to show that the pair-of-pants product is a
chain map, and the zero-dimensional ones are counted by it.

The following is assumed throughout. The perturbation and `J` are smooth on `S × V`, and `J` is
tamed by `ω` on `B`, and beyond some height of every end it depends only on `t` and `x` in the end
chart. Every `1`-periodic orbit in `B` of an end Hamiltonian is nondegenerate, and the suspended
Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz. For the charts, `J`, its
derivative `J'` in the target point and the derivative `G'` of the zeroth-order term of the Floer
equation in the orthonormal frame are bounded on `S × V`, `J'` and `G'` are uniformly equicontinuous
in the target point, uniformly over `S`, and the energy bound is not a restriction: every solution
of finite energy in `B` with the actions `a_q` has energy at most `E`. For the pair-of-pants
perturbation of bounded Hamiltonians `H_q` this last condition holds for a suitable `E`
(`TauCeti.SymplecticForm.floerPairsOfPants_pairOfPantsPerturbation_subset`).

The proof has two parts.

* **The zero set.** The maps `v + ξ` with `ξ ∈ W^{1,p}_0(S, V)` small are Floer pairs of pants with
  the same actions at the ends exactly when `ξ` is a zero of a map `W^{1,p}_0 → Lᵖ` that is strictly
  differentiable at `0`, with derivative `D_v`. Since `D_v` is onto, the implicit function theorem
  gives a chart of the zero set in `ℝⁿ`, the dimension of the kernel of `D_v`.
* **Every nearby solution is in the zero set.** Solutions `w_k` with the same actions at the ends
  that converge to `u` in the compact-open topology converge to it in `C¹`, locally uniformly on
  `S`, and lose no energy at the ends. So they are `u + ξ_k` with `ξ_k → 0` in `W^{1,p}_0`. Hence
  `ξ ↦ v + ξ` is a homeomorphism from the small zeros onto an open subset of the moduli space.

## Main definitions

* `TauCeti.SymplecticForm.floerPairsOfPantsSpace`: the moduli space, a set in `C(S, V)`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `floerPairsOfPants_pairOfPantsPerturbation_subset`: the energy bound for the pair-of-pants
  perturbation of bounded Hamiltonians.
* `eventually_nhds_exists_norm_le_eq_add_continuousValue`: solutions close to `u` in the
  compact-open topology are close to it in `W^{1,p}`.
* `exists_hasStrictFDerivAt_forall_eq_zero_iff_mem_floerPairsOfPants`: the solutions `v + ξ` are the
  zeros of a map which is strictly differentiable at `0`.
* `exists_openPartialHomeomorph_floerPairsOfPantsSpace`: the chart at a regular solution.
* `nonempty_chartedSpace_floerPairsOfPantsSpace`: a regular moduli space is a manifold.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix A.3, on moduli spaces of regular
  solutions as manifolds.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the manifolds of trajectories.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Space

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {E : ℝ} {a : Puncture → ℝ}

/-- The **moduli space of Floer pairs of pants with prescribed actions at the ends**, in a
symplectic vector space: the set of continuous maps on the pair of pants `S = ℂ ∖ {0, 1}` which are
restrictions of the maps in `TauCeti.SymplecticForm.floerPairsOfPants`, with the compact-open
topology of `C(S, V)`. -/
def floerPairsOfPantsSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : Puncture → ℝ → V → ℝ) (B : Set V) (E : ℝ)
    (a : Puncture → ℝ) : Set C(thricePuncturedSphereReal, V) :=
  {f | ∃ u ∈ ω.floerPairsOfPants K J H B E a, ∀ z, f z = u z}

@[simp]
theorem mem_floerPairsOfPantsSpace {f : C(thricePuncturedSphereReal, V)} :
    f ∈ ω.floerPairsOfPantsSpace K J H B E a ↔
      ∃ u ∈ ω.floerPairsOfPants K J H B E a, ∀ z, f z = u z :=
  Iff.rfl

/-- A map `f : C(S, V)` lies in the moduli space exactly when an extension `u` of `f` to the plane,
no matter which, is a Floer pair of pants. -/
theorem mem_floerPairsOfPantsSpace_iff_of_forall_apply_eq {f : C(thricePuncturedSphereReal, V)}
    {u : ℝ × ℝ → V} (h : ∀ z, f z = u z) :
    f ∈ ω.floerPairsOfPantsSpace K J H B E a ↔ u ∈ ω.floerPairsOfPants K J H B E a :=
  ⟨fun ⟨_, hv, hfv⟩ ↦ (mem_floerPairsOfPants_congr fun z hz ↦
    (hfv ⟨z, hz⟩).symm.trans (h ⟨z, hz⟩)).1 hv, fun hu ↦ ⟨u, hu, h⟩⟩

/-- The moduli space of Floer pairs of pants is second countable. -/
theorem secondCountableTopology_floerPairsOfPantsSpace :
    SecondCountableTopology (ω.floerPairsOfPantsSpace K J H B E a) := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  infer_instance

/-- **The energy bound for the pair-of-pants perturbation.** Let `K` be the pair-of-pants
perturbation (`TauCeti.Floer.pairOfPantsPerturbation`) of smooth `1`-periodic Hamiltonians with
`|H_q| ≤ b_q`, and let the smooth structures `J(z, x)` be tamed by `ω` for `x ∈ B`. Then every Floer
pair of pants in `B` with finite energy and actions `a_q` at the ends has energy at most
`∑ q, a_q + ∑ q, b_q`. The `a_q` are read in the positive end charts, so that `a_∞` is minus the
action of the output orbit. -/
theorem floerPairsOfPants_pairOfPantsPerturbation_subset (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H q))) {b : Puncture → ℝ}
    (hb : ∀ q t x, |H q t x| ≤ b q)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) (E' : ℝ) :
    ω.floerPairsOfPants (pairOfPantsPerturbation H) J H B E' a ⊆
      ω.floerPairsOfPants (pairOfPantsPerturbation H) J H B (∑ q, a q + ∑ q, b q) a := by
  intro u hu
  have hK (v : ℂ) := contDiffOn_uncurry_pairOfPantsPerturbation hH hHs v
  have hus := contDiffOn_of_mem_floerPairsOfPants ((hK 1).of_le (by simp))
    ((hK Complex.I).of_le (by simp)) hJ hu
  refine mem_floerPairsOfPants.2 ⟨contDiffOn_one_of_mem_floerPairsOfPants hu,
    mapsTo_of_mem_floerPairsOfPants hu, fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu, ?_,
    tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu⟩
  -- Read in the end charts, the actions of the loops of `u` along the end `q` tend to `±a_q`.
  have h := ω.lintegral_floerEnergyDensity_pairOfPantsPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by simp)) hb (hus.of_le (by simp))
    (fun z hz ↦ hJt z hz _ (mapsTo_of_mem_floerPairsOfPants hu hz))
    (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hu) (a := fun q ↦ q.endSign * a q)
    fun q ↦ ?_
  · have hS : {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1} = thricePuncturedSphereReal :=
      ext fun _ ↦ mem_thricePuncturedSphereReal_iff.symm
    simpa only [hS, ← mul_assoc, endSign_mul_self, one_mul] using h
  refine ((tendsto_hamiltonianAction_of_mem_floerPairsOfPants hu q).const_mul q.endSign).congr
    fun s ↦ ?_
  rw [hamiltonianAction_positiveEndHamiltonian (hH q)
    (fun t ↦ by simp only [comp_apply, positiveEndChart_add_one]), ← mul_assoc, endSign_mul_self,
    one_mul]
  simp only [comp_apply, positiveEndChart_mk, ← mul_assoc, endSign_mul_self, one_mul, endChart_mk]

end Space

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V} {E : ℝ} {a : Puncture → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  {L : Puncture → ℝ≥0}
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))

include hKH hH hB hJeq hL hnd hKs hKt hJ hJt

/-- **Nearby Floer pairs of pants are close in `W^{1,p}`.** Let `K` be equal to `H_q(t) dt` beyond
`T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be
smooth on `S × V`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` tamed by `ω` for `x` in a compact set `B`.
Suppose that beyond `T₀` the structures `J(z, x)` read in the positive end chart `φ'_r` of every end
are `J_r(t, x)`, that the suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `2 < p < ∞`, and let `u` be a Floer pair of pants in `B`. For every `ε > 0`, all Floer pairs of
pants with the same actions at the ends which are close enough to `u` in the compact-open topology
of `C(S, V)` are of the form `u + ξ` on `S`, with `ξ ∈ W^{1,p}_0(S, V)` of norm at most `ε`. -/
theorem eventually_nhds_exists_norm_le_eq_add_continuousValue (hp : 2 < p) (hpt : p ≠ ∞)
    (f : ω.floerPairsOfPantsSpace K J H B E a) {u : ℝ × ℝ → V} (hfu : ∀ z, f.val z = u z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 f, ∃ x : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖x‖ ≤ ε ∧
      ∀ z : thricePuncturedSphereReal, g.val z =
        u z + continuousValue p hasBoundedGeometry_cylindricalWeight x z := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hS := isOpen_thricePuncturedSphereReal
  have : LocallyCompactSpace thricePuncturedSphereReal := hS.locallyCompactSpace
  have hsmooth {E : ℝ} {w : ℝ × ℝ → V} (hw : w ∈ ω.floerPairsOfPants K J H B E a) :=
    contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hw
  have hu := (mem_floerPairsOfPantsSpace_iff_of_forall_apply_eq hfu).1 f.property
  by_contra hcon
  obtain ⟨g, hg, hgε⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  choose w hw hgw using fun n ↦ mem_floerPairsOfPantsSpace.1 (g n).property
  -- The pairs of pants `w n` converge to `u` locally uniformly on `S`.
  have hwu : TendstoLocallyUniformlyOn w u atTop thricePuncturedSphereReal := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      ((continuous_subtypeVal.tendsto f).comp hg)
    convert h using 1
    · exact funext₂ fun n z ↦ (hgw n z).symm
    · exact funext fun z ↦ (hfu z).symm
  -- Along a subsequence they converge in `C¹`, locally uniformly on `S`, hence in `W^{1,p}`.
  obtain ⟨φ, -, hφ, -, v, -, -, hv, hdv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants hKH hH hB hJeq hL hnd hKs hKt
      hJ hJt (le_max_right E 0) fun n ↦ by simpa only [floerPairsOfPants_max_zero] using hw n
  have hvu : EqOn v u thricePuncturedSphereReal := fun z hz ↦ tendsto_nhds_unique
    (hv.tendsto_at hz) ((hwu.tendsto_at hz).comp hφ.tendsto_atTop)
  have hdvu : EqOn (fderiv ℝ v) (fderiv ℝ u) thricePuncturedSphereReal := fun z hz ↦
    (hvu.eventuallyEq_of_mem (hS.mem_nhds hz)).fderiv_eq
  obtain ⟨-, hmem, hlim⟩ :=
    exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants hKH hH hB
      (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)) hJeq hL hnd hKs hKt
      hJ hu (fun n ↦ hw (φ n)) (hv.congr_right hvu) (hdv.congr_right hdvu) p hpt
  obtain ⟨n, hn, hnε⟩ := (hmem.and (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε)))).exists
  have hC : ContDiffOn ℝ 2 (w (φ n) - u) thricePuncturedSphereReal :=
    ((hsmooth (hw _)).sub (hsmooth hu)).of_le hle
  refine hgε (φ n) ⟨⟨_, toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt hC hn⟩, ?_,
    fun z ↦ ?_⟩
  · change ‖hn.toLp _‖ ≤ ε
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hnε
  · rw [eqOn_continuousValue_of_ae_eq hasBoundedGeometry_cylindricalWeight hp hpt hC.continuousOn
      (hn.coeFn_toLp.mono fun z hz ↦ by rw [hz, orthonormalJet_apply]) z.property, hgw,
      Pi.sub_apply, add_sub_cancel]

/-- Let `v` be a Floer pair of pants and let `Z` be the set of the `x ∈ W^{1,p}_0(S, V)` of norm
less than `r` for which `v + x` is a Floer pair of pants. Then `x ↦ v + x` is a homeomorphism of `Z`
onto an open subset of the moduli space. -/
private theorem exists_isOpenEmbedding_add_continuousValue (hp : 2 < p) (hpt : p ≠ ∞)
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) {r : ℝ}
    {Z : Set (W1p V thricePuncturedSphereReal cylindricalWeight p)}
    (hZ : ∀ x, x ∈ Z ↔ ‖x‖ < r ∧
      (fun z ↦ v z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∈
        ω.floerPairsOfPants K J H B E a) :
    ∃ G : Z → ω.floerPairsOfPantsSpace K J H B E a, IsOpenEmbedding G ∧ ∀ x z, (G x).val z =
      v z + continuousValue p hasBoundedGeometry_cylindricalWeight x.val z := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  set ι := continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight
  have hsmooth {w : ℝ × ℝ → V} (hw : w ∈ ω.floerPairsOfPants K J H B E a) :
      ContDiffOn ℝ 1 w thricePuncturedSphereReal := contDiffOn_one_of_mem_floerPairsOfPants hw
  let G : Z → ω.floerPairsOfPantsSpace K J H B E a := fun x ↦
    ⟨⟨fun z ↦ v z + ι x.val z, (hsmooth ((hZ x).1 x.property).2).continuousOn.domRestrict⟩,
      _, ((hZ x).1 x.property).2, fun _ ↦ rfl⟩
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact ((hsmooth hv).continuousOn.domRestrict.comp continuous_snd).add
      ((ι.continuous.comp continuous_subtypeVal.fst').eval continuous_subtypeVal.snd')
  have hGi : Injective G := fun x y hxy ↦ Subtype.ext <| by
    refine eq_of_eqOn_continuousValue hasBoundedGeometry_cylindricalWeight hp hpt
      (((hsmooth ((hZ x).1 x.property).2).sub (hsmooth hv)).congr fun z _ ↦
        (add_sub_cancel_left (v z) (ι x.val z)).symm) fun z hz ↦ ?_
    exact add_left_cancel (congrArg (fun g ↦ g.val ⟨z, hz⟩) hxy)
  refine ⟨G, .of_continuous_injective_isOpenMap hGc hGi (isOpenMap_iff_nhds_le.2 fun x s hs ↦ ?_),
    fun _ _ ↦ rfl⟩
  -- A pair of pants close to `v + x` is `v + (x + y)` with `y` small, so it is a value of `G`.
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hs)
  have hxr := ((hZ x).1 x.property).1
  have hε : 0 < min ρ (r - ‖x.val‖) / 2 := half_pos (lt_min hρ (sub_pos.2 hxr))
  filter_upwards [eventually_nhds_exists_norm_le_eq_add_continuousValue hKH hH hB hJeq hL hnd hKs
    hKt hJ hJt hp hpt (G x) (u := fun z ↦ v z + ι x.val z) (fun _ ↦ rfl) hε] with g ⟨y, hy, hgy⟩
  have hgy' (z : thricePuncturedSphereReal) : g.val z = v z + ι (x.val + y) z := by
    rw [hgy, map_add, add_apply, add_assoc]
  have hyρ : ‖y‖ < ρ := by linarith [min_le_left ρ (r - ‖x.val‖)]
  have hyr : ‖x.val + y‖ < r := by
    linarith [norm_add_le x.val y, min_le_right ρ (r - ‖x.val‖)]
  have hmem : x.val + y ∈ Z := (hZ _).2
    ⟨hyr, (mem_floerPairsOfPantsSpace_iff_of_forall_apply_eq hgy').1 g.property⟩
  have hGg : G ⟨x.val + y, hmem⟩ = g :=
    Subtype.ext (ContinuousMap.ext fun z ↦ (hgy' z).symm)
  exact hGg ▸ hρs (by simpa [Subtype.dist_eq, dist_eq_norm] using hyρ)

variable {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
  {CJ : ℝ} {KJ LG : ℝ≥0}
  (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
  (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
    HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
  (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
  (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
  (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
    HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
  (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
  (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
  (hE : ∀ E', ω.floerPairsOfPants K J H B E' a ⊆ ω.floerPairsOfPants K J H B E a)

include hJC hJ' hJ'K hJ'u hG' hG'K hG'u hE

/-- **Floer pairs of pants near a Floer pair of pants are the zeros of a section.** For data as in
`TauCeti.SymplecticForm.eventually_nhds_exists_norm_le_eq_add_continuousValue`, suppose moreover
that `J` is bounded on `S × V`, that its derivative `J'` in the target point and the derivative `G'`
of the zeroth-order term in the orthonormal frame are bounded on `S × V` and uniformly
equicontinuous in the target point, uniformly over `S`, and that every Floer pair of pants in `B` of
finite energy with actions `a` at the ends has energy at most `E`.

Let `v` be a Floer pair of pants in `B` with actions `a`, and let `2 < p < ∞`. There is a map
`F : W^{1,p}_0(S, V) → Lᵖ(S, V)` with `F 0 = 0`, strictly differentiable at `0` with derivative the
linearized operator `D_v`, such that for the `x` with `v + x` in `B`, `F x = 0` exactly when `v + x`
is a Floer pair of pants with actions `a`. -/
theorem exists_hasStrictFDerivAt_forall_eq_zero_iff_mem_floerPairsOfPants (hp : 2 < p)
    (hpt : p ≠ ∞) {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) :
    ∃ F : W1p V thricePuncturedSphereReal cylindricalWeight p →
        Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight),
      F 0 = 0 ∧
      HasStrictFDerivAt F (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) 0 ∧
      ∀ x : W1p V thricePuncturedSphereReal cylindricalWeight p,
        (∀ z ∈ thricePuncturedSphereReal,
          v z + continuousValue p hasBoundedGeometry_cylindricalWeight x z ∈ B) →
        (F x = 0 ↔ (fun z ↦ v z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∈
          ω.floerPairsOfPants K J H B E a) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hS := isOpen_thricePuncturedSphereReal
  -- The zeroth-order term and the derivatives `J'` and `G'` are continuous on `S × V`.
  obtain ⟨hGc, hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hS
    isWeight_cylindricalWeight.continuousOn isWeight_cylindricalWeight.pos
    (hJ.of_le (hle (n := 1))) (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
    hJ' hG'
  -- The Hamiltonian vector fields are differentiable over `S`.
  have hX {k : ℝ × ℝ → V → ℝ}
      (hk : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry k) (thricePuncturedSphereReal ×ˢ univ)) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      DifferentiableAt ℝ (ω.hamiltonianVectorField (k z)) y :=
    ((ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) ((hk.of_le (hle (n := 2))).contDiffAt
      ((hS.prod isOpen_univ).mem_nhds ⟨hz, mem_univ y⟩))).differentiableAt one_ne_zero).comp y
        ((differentiableAt_const z).prodMk differentiableAt_id)
  -- The derivative of `v` is bounded in the cylindrical metric.
  obtain ⟨C, hC⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le
    (contDiffOn_one_of_mem_floerPairsOfPants hv) fun r ↦
      (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
        (forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)) (hJeq r) (hL r) (hnd r)
        hKs hKt hJ hv).2
  obtain ⟨F, hF0, hF, hiff⟩ := ω.exists_hasStrictFDerivAt_forall_eq_zero_iff_of_finite_compl
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt
    hJ.continuousOn hGc hJ'c hG'c hJC hJ' hJ'K hJ'u hG' hG'K hG'u (hX hKs) (hX hKt)
    (contDiffOn_one_of_mem_floerPairsOfPants hv).continuousOn (B := C * ‖((0, 1) : ℝ × ℝ)‖)
    (fun z hz ↦ (((√(cylindricalWeight z))⁻¹ • fderiv ℝ v z).le_opNorm (0, 1)).trans
      (by gcongr; exact hC z hz))
    (fun z hz ↦ (ω.floerOperator_eq_zero_iff J _ _ v z).2
      (isComplexLinearMap_of_mem_floerPairsOfPants hv hz))
  refine ⟨F, hF0, hF, fun x hx ↦ (hiff x).trans ?_⟩
  rw [← exists_add_continuousValue_mem_floerPairsOfPants_iff hKH hH hB hJeq hL hnd hKs hKt hJ hJt hp
    hpt hv hx]
  exact ⟨fun ⟨E', h⟩ ↦ hE E' h, fun h ↦ ⟨E, h⟩⟩

/-- **The moduli space of Floer pairs of pants is locally Euclidean at a regular solution.** For
data as in
`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_forall_eq_zero_iff_mem_floerPairsOfPants`, let `v`
be a Floer pair of pants with values in a compact set `B₀` of which `B` is a neighbourhood, and
suppose that, for some `2 < p < ∞`, its linearized operator
`D_v : W^{1,p}_0(S, V) → Lᵖ(S, V)` is onto and Fredholm of index `n`. Then a neighbourhood of `v` in
the moduli space `TauCeti.SymplecticForm.floerPairsOfPantsSpace` is homeomorphic to an open subset
of `ℝⁿ`. -/
theorem exists_openPartialHomeomorph_floerPairsOfPantsSpace (hp : 2 < p) (hpt : p ≠ ∞)
    {B₀ : Set V} (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
    (f : ω.floerPairsOfPantsSpace K J H B E a) {v : ℝ × ℝ → V} (hfv : ∀ z, f.val z = v z)
    (hvB₀ : MapsTo v thricePuncturedSphereReal B₀)
    (hsurj : Surjective
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hFred : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm) {n : ℕ}
    (hn : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).index = n) :
    ∃ φ : OpenPartialHomeomorph (ω.floerPairsOfPantsSpace K J H B E a)
      (EuclideanSpace ℝ (Fin n)), f ∈ φ.source := by
  have hv := (mem_floerPairsOfPantsSpace_iff_of_forall_apply_eq hfv).1 f.property
  obtain ⟨F, hF0, hF, hFiff⟩ :=
    exists_hasStrictFDerivAt_forall_eq_zero_iff_mem_floerPairsOfPants hKH hH hB hJeq hL hnd hKs hKt
      hJ hJt hJC hJ' hJ'K hJ'u hG' hG'K hG'u hE hp hpt hv
  have hlevel := hF.eventually_isCompact_and_exists_isOpenEmbedding_levelSet hsurj hFred
    (((ContinuousLinearMap.finrank_ker_eq_iff_index_eq _) hsurj).2 hn)
  -- For small `x` the map `v + x` takes values in `B`.
  obtain ⟨δ, hδ, hδB⟩ := (Metric.hasBasis_nhdsSet_thickening hB₀).mem_iff.1 hB₀B
  obtain ⟨r₀, hr₀, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight).continuous.norm.tendsto'
      0 0 (by simp) |>.eventually_lt_const hδ)
  obtain ⟨r, ⟨-, e, he⟩, hr⟩ := (hlevel.and (Ioo_mem_nhdsGT hr₀)).exists
  have hxB (x : W1p V thricePuncturedSphereReal cylindricalWeight p) (hx : ‖x‖ < r) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) :
      v z + continuousValue p hasBoundedGeometry_cylindricalWeight x z ∈ B :=
    hδB (Metric.mem_thickening_iff.2 ⟨v z, hvB₀ hz, by
      simpa using (BoundedContinuousFunction.norm_coe_le_norm _ z).trans_lt
        (hsmall (by simpa using hx.trans hr.2))⟩)
  obtain ⟨G, hG, hGv⟩ := exists_isOpenEmbedding_add_continuousValue hKH hH hB hJeq hL hnd hKs hKt hJ
    hJt hp hpt hv (r := r) (Z := Metric.ball 0 r ∩ {x | F x = F 0}) fun x ↦ by
      rw [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, hF0]
      exact and_congr_right fun hx ↦ hFiff x (hxB x hx)
  let x₀ : ↥(Metric.ball 0 r ∩ {x | F x = F 0}) := ⟨0, Metric.mem_ball_self hr.1, rfl⟩
  have : Nonempty ↥(Metric.ball 0 r ∩ {x | F x = F 0}) := ⟨x₀⟩
  have he' := (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isOpenEmbedding.comp he
  refine ⟨(he'.toOpenPartialHomeomorph _).liftOpenEmbedding hG, x₀, mem_univ _, Subtype.ext
    (ContinuousMap.ext fun z ↦ ?_)⟩
  rw [hGv, hfv]
  simp [x₀]

/-- **A regular moduli space of Floer pairs of pants is a manifold.** For data as in
`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_forall_eq_zero_iff_mem_floerPairsOfPants`, suppose
that each Floer pair of pants in `B` with actions `a` takes values in a compact set of which `B` is
a neighbourhood, and that, for some `2 < p < ∞` and `n`, their linearized operators
`W^{1,p}_0(S, V) → Lᵖ(S, V)` are onto and Fredholm of index `n`. Then the moduli space
`TauCeti.SymplecticForm.floerPairsOfPantsSpace`, which is Hausdorff as a subspace of `C(S, V)` and
second countable by `TauCeti.SymplecticForm.secondCountableTopology_floerPairsOfPantsSpace`, is a
topological manifold modelled on `ℝⁿ`. -/
theorem nonempty_chartedSpace_floerPairsOfPantsSpace (hp : 2 < p) (hpt : p ≠ ∞)
    (hconf : ∀ u ∈ ω.floerPairsOfPants K J H B E a,
      ∃ B₀, IsCompact B₀ ∧ B ∈ 𝓝ˢ B₀ ∧ MapsTo u thricePuncturedSphereReal B₀)
    (hsurj : ∀ u ∈ ω.floerPairsOfPants K J H B E a, Surjective
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hFred : ∀ u ∈ ω.floerPairsOfPants K J H B E a,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm) {n : ℕ}
    (hn : ∀ u ∈ ω.floerPairsOfPants K J H B E a,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index = n) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n))
      (ω.floerPairsOfPantsSpace K J H B E a)) := by
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun f ↦ ?_
  obtain ⟨u, hu, hfu⟩ := mem_floerPairsOfPantsSpace.1 f.property
  obtain ⟨B₀, hB₀, hB₀B, huB₀⟩ := hconf u hu
  exact exists_openPartialHomeomorph_floerPairsOfPantsSpace hKH hH hB hJeq hL hnd hKs hKt hJ hJt hJC
    hJ' hJ'K hJ'u hG' hG'K hG'u hE hp hpt hB₀ hB₀B f hfu huB₀ (hsurj u hu) (hFred u hu) (hn u hu)

end TauCeti.SymplecticForm
