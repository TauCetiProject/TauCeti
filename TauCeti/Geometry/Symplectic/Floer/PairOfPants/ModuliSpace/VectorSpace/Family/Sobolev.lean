/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Family
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence.SameEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Decay
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Perturbation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# The solutions of a family of Floer equations as weak solutions in `W^{1,p} × P`

Let `(K_p, J_p)` be a smooth family of data on the pair of pants `S = ℂ ∖ {0, 1}`, for `p` in an
open subset `O` of a finite-dimensional normed space `P`, with values in a symplectic vector space
`(V, ω)` and with the same ends for all `p`. The solutions of the family are the pairs `(p, u)` of a
parameter `p ∈ O` and a Floer pair of pants `u` for the data at `p`. Those with values in a compact
set `B` and with given nondegenerate orbits `y_r` at the ends form a subspace of `P × C(S, V)`, for
the topology of locally uniform convergence on `S`.

Fix one of them, `(p₀, w)`. This file identifies the space of solutions, for `2 < q < ∞`, with a
subspace of `W^{1,q}_0(S, V) × P`, for the Sobolev space of the cylindrical metric: sending `(p, u)`
to the class of `u - w` and to `p` is a homeomorphism onto the set of the pairs `(ξ, p)`, `p ∈ O`,
for which `w + ξ` takes values in `B` and solves the Floer equation of the data at `p` weakly
(`TauCeti.SymplecticForm.exists_isEmbedding_floerPairOfPantsFamilySpace`). These pairs are zeros of
one section, `TauCeti.SymplecticForm.floerConformalFamilySection`, so the implicit function theorem
describes them near `(0, p₀)` when its derivative, the extended operator, is onto.

For a single datum this is `TauCeti.SymplecticForm.exists_isEmbedding_floerPairOfPantsSpace`. There
are two differences.

* **Continuity.** Solutions `(p_n, u_n) → (p, u)` converge in `W^{1,q}` by compactness for the
  family: a subsequence of the `u_n` converges in `C¹`, locally uniformly on `S`, and no energy is
  lost at the ends, since the actions there are those of `u`. This needs one energy bound for all
  the `u_n`. It comes from the actions at the ends and a bound for the curvature of the `K_p`
  uniform over compact sets of parameters.
* **Surjectivity.** The reference map `w` solves the equation at `p₀` only. But it has the right
  behaviour at the ends, where the data do not depend on the parameter, and this is enough for a
  weak solution `w + ξ` at `p` to be a Floer pair of pants of finite energy
  (`TauCeti.SymplecticForm.exists_forall_add_continuousValue_mem_floerPairsOfPants`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli
  spaces.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on homotopies of the data on a surface.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {O : Set P} {L : Puncture → ℝ≥0}
  {y : Puncture → ℝ → V}

/-- The map `x ↦ w + ξ` from `W^{1,q}_0(S, V)` to `C(S, V)`, for the continuous representative `ξ`
of `x`, is continuous. -/
private theorem exists_continuous_forall_apply_eq_add_continuousValue (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {w : ℝ × ℝ → V} (hw : ContinuousOn w thricePuncturedSphereReal) :
    ∃ G : W1p V thricePuncturedSphereReal cylindricalWeight q → C(thricePuncturedSphereReal, V),
      Continuous G ∧ ∀ x z,
        G x z = w z + continuousValue q hasBoundedGeometry_cylindricalWeight x z := by
  let w' : C(thricePuncturedSphereReal, V) := ⟨_, hw.domRestrict⟩
  refine ⟨fun x ↦ w' + (continuousValue q
    hasBoundedGeometry_cylindricalWeight x).toContinuousMap.restrict _, ?_, fun _ _ ↦ rfl⟩
  exact continuous_const.add <| (ContinuousMap.continuous_restrict _).comp <|
    ContinuousMap.continuous_of_continuous_uncurry _
      (((continuousValue q hasBoundedGeometry_cylindricalWeight).continuous.comp
        continuous_fst).eval continuous_snd)

variable (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J p z x))
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))

include hKs hKt hJ in
/-- The Floer pairs of pants for the data at one parameter are smooth. -/
private theorem contDiffOn_of_mem_floerPairsOfPants_family {p : P} (hp : p ∈ O) {E : ℝ}
    {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants (K p) (J p) H B E a) :
    ContDiffOn ℝ 2 u thricePuncturedSphereReal :=
  (contDiffOn_of_mem_floerPairsOfPants
    ((hKs.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp).of_le (by simp))
    ((hKt.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp).of_le (by simp))
    (hJ.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp) hu).of_le (WithTop.coe_le_coe.2 le_top)

include hKH hH hB hJt hJeq hL hnd hKs hKt hJ in
/-- **Weak solutions at another parameter.** Let `w` be a Floer pair of pants for the data at `p₀`
whose loops converge to `y_r` along every end `r`. If `w + ξ` takes values in `B` and solves the
Floer equation of the data at `p` weakly, then it is a Floer pair of pants for the data at `p`, and
its loops converge to `y_r` too. -/
private theorem exists_add_continuousValue_mem_floerPairsOfPants_family {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) {p₀ p : P} (hp₀ : p₀ ∈ O) (hp : p ∈ O) {E : ℝ} {w : ℝ × ℝ → V}
    (hw : w ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop)
    {x : W1p V thricePuncturedSphereReal cylindricalWeight q}
    (hxB : ∀ z ∈ thricePuncturedSphereReal,
      w z + continuousValue q hasBoundedGeometry_cylindricalWeight x z ∈ B)
    (hx : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      ω.floerConformalFamilyField hasBoundedGeometry_cylindricalWeight
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w (x, p) z = 0) :
    (∃ E', (fun z ↦ w z + continuousValue q hasBoundedGeometry_cylindricalWeight x z) ∈
        ω.floerPairsOfPants (K p) (J p) H B E' fun r ↦
          ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) ∧
      ∀ r, TendstoUniformly (fun s t ↦
        ((fun z ↦ w z + continuousValue q hasBoundedGeometry_cylindricalWeight x z) ∘
          positiveEndChart r) (s, t)) (y r) atTop := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hws := (contDiffOn_of_mem_floerPairsOfPants_family hKs hKt hJ hp₀ hw).of_le one_le_two
  have hs : MapsTo (Prod.mk p) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp
  have hs₀ : MapsTo (Prod.mk p₀) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp₀
  have hJtB {p : P} (hp : p ∈ O) (z) (hz : z ∈ thricePuncturedSphereReal) (x) (_ : x ∈ B) :=
    hJt p hp z hz x
  have hKs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ) := hKs.comp_prodMap_prodMk_right hs
  have hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ) := hKt.comp_prodMap_prodMk_right hs
  have hKs₀ := hKs.comp_prodMap_prodMk_right hs₀
  have hKt₀ := hKt.comp_prodMap_prodMk_right hs₀
  have hJ₀ := hJ.comp_prodMap_prodMk_right hs₀
  -- By elliptic regularity `w + ξ` is a smooth solution at `p`.
  obtain ⟨hus, hufl⟩ :=
    contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
      hasBoundedGeometry_cylindricalWeight hq hqt (ℓ := ⊤) le_top
      (hJ.comp_prodMap_prodMk_right hs) hKs₁ hKt₁ hws (hx.mono fun z hz ↦ by
        simpa only [floerConformalFamilyField_def, LinearMap.coe_toContinuousLinearMap'] using hz)
  have hJet := fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames (hJtB hp₀) (hJeq p₀ hp₀ r)
  -- The loops `y_r` are orbits.
  have hy (r : Puncture) (t : ℝ) : HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t := by
    obtain ⟨⟨y', -, hy, -, hwy', -⟩, -⟩ :=
      exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH p₀ hp₀ r)
        (hH r) hB (hJet r) (hJeq p₀ hp₀ r) (hL r) (hnd r) hKs₀ hKt₀ hJ₀ hw
    obtain rfl : y r = y' :=
      funext fun t ↦ tendsto_nhds_unique ((hwy r).tendsto_at t) (hwy'.tendsto_at t)
    exact hy t
  obtain ⟨E', hE'⟩ := exists_forall_add_continuousValue_mem_floerPairsOfPants (hKH p hp) hH hB
    (hJtB hp) (hJeq p hp) (hKs₁.of_le (hle (n := 3))) (hKt₁.of_le (hle (n := 3)))
    ((hJ.comp_prodMap_prodMk_right hs).of_le (hle (n := 2))) hy
  -- The derivative of `w` converges along the ends, where the data at `p₀` and at `p` agree.
  obtain ⟨κ, hκ, C, hC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants
      (hKH p₀ hp₀) hH hB hJet (hJeq p₀ hp₀) hL hnd hKs₀ hKt₀ hJ₀ hw hwy
  exact ⟨⟨E', hE' hq hqt hws hwy (fun r ↦ Metric.tendstoUniformly_iff.2 fun ε hε ↦
    (hC.and ((Real.tendsto_const_mul_exp_neg_mul_atTop C hκ).eventually_lt_const hε)).mono
      fun s hs t ↦ (dist_zero_left _).trans_lt <|
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hs.1 r t)).trans_lt hs.2) x
    (hus.of_le (hle (n := 3))) hxB hufl⟩, fun r ↦
      tendstoUniformly_add_continuousValue_comp_positiveEndChart hq hqt x r (hwy r)⟩

variable [FiniteDimensional ℝ P]

include hO hKH hH hB hJt hJeq hL hnd hKs hKt hJ in
/-- **Convergence in `W^{1,q}` of solutions of the family.** If solutions `(p_n, u_n)` of the family
in `B` converge to a solution `(p₀, v)` with the same ends, locally uniformly on `S`, then the
orthonormal jets of `u_n - v` tend to zero in `L^q`. -/
private theorem tendsto_eLpNorm_orthonormalJet_sub_of_tendsto_family {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hqt : q ≠ ∞) {f : ℕ → P × C(thricePuncturedSphereReal, V)}
    {g : P × C(thricePuncturedSphereReal, V)}
    (hf : ∀ n, f n ∈ ω.floerPairOfPantsFamilySpace K J H B O y)
    (hg : g ∈ ω.floerPairOfPantsFamilySpace K J H B O y) (hfg : Tendsto f atTop (𝓝 g))
    {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} (hu : ∀ n z, (f n).2 z = u n z) (hv : ∀ z, g.2 z = v z) :
    Tendsto (fun n ↦ eLpNorm (orthonormalJet cylindricalWeight (u n - v)) q
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) atTop (𝓝 0) := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  simp only [mem_floerPairOfPantsFamilySpace] at hf hg
  have hp (n) := (hf n).1
  have hJet (r t x) (_ : x ∈ B) : ω.Tames (Je r t x) :=
    forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Tames
      (fun z hz x _ ↦ hJt g.1 hg.1 z hz x) (hJeq g.1 hg.1 r) t x (mem_univ x)
  have huv (z) (hz : z ∈ thricePuncturedSphereReal) :
      Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)) := by
    rw [← hv ⟨z, hz⟩]
    exact (((ContinuousEvalConst.continuous_eval_const (⟨z, hz⟩ :
      thricePuncturedSphereReal)).comp continuous_snd).tendsto g |>.comp hfg).congr
        fun n ↦ hu n ⟨z, hz⟩
  -- The parameters lie in a compact set, so all these maps satisfy one energy bound.
  have hC : IsCompact (insert g.1 (range fun n ↦ (f n).1)) :=
    ((continuous_fst.tendsto g).comp hfg).isCompact_insert_range
  have hCO : insert g.1 (range fun n ↦ (f n).1) ⊆ O := insert_subset hg.1 (range_subset_iff.2 hp)
  have hpC (n) : (f n).1 ∈ insert g.1 (range fun n ↦ (f n).1) :=
    mem_insert_of_mem _ (mem_range_self n)
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨E, hE₀, hE⟩ := exists_forall_mem_floerPairsOfPants_of_mem_floerPairOfPantsFamilySpace hO
    (fun p hp ↦ hKH p (hCO hp)) hH hB (fun p hp z hz x _ ↦ hJt p (hCO hp) z hz x)
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2))) hC hCO y
  replace hu (n) := hE (f n) (mem_floerPairOfPantsFamilySpace.2 ⟨hpC n, (hf n).2⟩) _ (hu n)
  replace hv := hE g (mem_floerPairOfPantsFamilySpace.2 ⟨mem_insert _ _, hg.2⟩) _ hv
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  -- A subsequence converges in `C¹`, locally uniformly on `S`, and its limit is `v`.
  obtain ⟨φ, -, hφ, -, -, -, -, v', -, hlim, hdlim⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants_family hO hKH hH hB hJeq hL
      hnd hKs hKt hJ hJt hC hCO hE₀ (fun n ↦ hpC (ns n)) fun n ↦ hu (ns n)
  have hvv' : EqOn v' v thricePuncturedSphereReal := fun z hz ↦
    tendsto_nhds_unique (hlim.tendsto_at hz) ((huv z hz).comp (hns.comp hφ.tendsto_atTop))
  exact ⟨φ, (exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants
    (K := fun c : O ↦ K c) (J := fun c : O ↦ J c) (fun c ↦ hKH c c.property) hH hB hJet
    (fun c ↦ hJeq c c.property) hL hnd
    (fun c ↦ hKs.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod c.property)
    (fun c ↦ hKt.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod c.property)
    (fun c ↦ hJ.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod c.property) (c₀ := ⟨g.1, hg.1⟩) hv
    (c := fun n ↦ ⟨(f (ns (φ n))).1, hp _⟩) (fun n ↦ hu (ns (φ n))) (hlim.congr_right hvv')
      (hdlim.congr_right fun z hz ↦ (eventuallyEq_of_mem
        (isOpen_thricePuncturedSphereReal.mem_nhds hz) hvv').fderiv_eq) q hqt).2.2⟩

include hO hKH hH hB hJt hJeq hL hnd hKs hKt hJ in
/-- The map `(p, u) ↦ u - w` from the solutions of the family to `W^{1,q}_0(S, V)` is defined and
continuous, for a solution `w` of the data at one parameter. -/
private theorem exists_continuous_ae_eq_orthonormalJet_sub_family {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hqt : q ≠ ∞) {p₀ : P} (hp₀ : p₀ ∈ O) {w : ℝ × ℝ → V}
    (hw : ∃ E, w ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ∃ Ψ : ω.floerPairOfPantsFamilySpace K J H B O y →
        W1p V thricePuncturedSphereReal cylindricalWeight q,
      Continuous Ψ ∧ ∀ f, ∀ u : ℝ × ℝ → V, (∀ z : thricePuncturedSphereReal, f.val.2 z = u z) →
        (Ψ f : Lp (V × V × V) q (areaMeasure thricePuncturedSphereReal cylindricalWeight))
          =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (u - w) := by
  have hS := isOpen_thricePuncturedSphereReal
  have : LocallyCompactSpace thricePuncturedSphereReal := hS.locallyCompactSpace
  have hmem (f : ω.floerPairOfPantsFamilySpace K J H B O y) :=
    mem_floerPairOfPantsFamilySpace.1 f.property
  obtain ⟨E₁, hw⟩ := hw
  choose u hfu hu huy using fun f : ω.floerPairOfPantsFamilySpace K J H B O y ↦
    mem_floerPairOfPantsSpace.1 (hmem f).2
  choose E₂ hu using hu
  have hu₂ (f) := contDiffOn_of_mem_floerPairsOfPants_family hKs hKt hJ (hmem f).1 (hu f)
  have hw₂ := contDiffOn_of_mem_floerPairsOfPants_family hKs hKt hJ hp₀ hw
  have hs {p : P} (hp : p ∈ O) :
      MapsTo (Prod.mk p) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp
  have hj (f) := memLp_orthonormalJet_sub_of_mem_floerPairsOfPants (hKH _ (hmem f).1)
    (hKH p₀ hp₀) hH hB (fun z hz x _ ↦ hJt _ (hmem f).1 z hz x)
    (fun z hz x _ ↦ hJt p₀ hp₀ z hz x) (hJeq _ (hmem f).1) (hJeq p₀ hp₀) hL hnd
    (hKs.comp_prodMap_prodMk_right (hs (hmem f).1))
    (hKt.comp_prodMap_prodMk_right (hs (hmem f).1))
    (hKs.comp_prodMap_prodMk_right (hs hp₀)) (hKt.comp_prodMap_prodMk_right (hs hp₀))
    (hJ.comp_prodMap_prodMk_right (hs (hmem f).1)) (hJ.comp_prodMap_prodMk_right (hs hp₀)) hqt
    (hu f) hw (huy f) hwy
  refine ⟨fun f ↦ ⟨(hj f).toLp _, toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hqt
    ((hu₂ f).sub hw₂) (hj f)⟩, ?_, fun f v hfv ↦ (hj f).coeFn_toLp.trans
      (orthonormalJet_ae_eq_of_eqOn hS fun z hz ↦ ?_)⟩
  · refine Continuous.subtype_mk (continuous_iff_seqContinuous.2 fun f g hfg ↦ ?_) _
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ hj (f n)) _ (hj g)).2 ?_
    refine (tendsto_eLpNorm_orthonormalJet_sub_of_tendsto_family hO hKH hH hB hJt hJeq hL hnd hKs
      hKt hJ hqt (fun n ↦ (f n).property) g.property ((continuous_subtypeVal.tendsto g).comp hfg)
      (fun n ↦ hfu (f n)) (hfu g)).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [ae_areaMeasure_mem (ρ := cylindricalWeight) hS.measurableSet] with z hz
    have hd (f) := ((hu₂ f).contDiffAt (hS.mem_nhds hz)).differentiableAt two_ne_zero
    have hdw := (hw₂.contDiffAt (hS.mem_nhds hz)).differentiableAt two_ne_zero
    simp only [Pi.sub_apply, orthonormalJet_apply, fderiv_sub (hd _) (hd _),
      fderiv_sub (hd _) hdw, sub_apply, Prod.mk_sub_mk, ← smul_sub, sub_sub_sub_cancel_right]
  · simp only [Pi.sub_apply, ← hfu f ⟨z, hz⟩, hfv ⟨z, hz⟩]

include hO hKH hH hB hJt hJeq hL hnd hKs hKt hJ in
/-- **The solutions of a family of Floer equations are weak solutions in `W^{1,q} × P`.** Let
`(K_p, J_p)`, `p ∈ O`, be a smooth family of data on `S = ℂ ∖ {0, 1}` with values in `V` and the
same ends for all `p`, with every structure `J_p(z, x)` tamed by `ω` and every `1`-periodic orbit in
the compact set `B` of the Hamiltonians at the ends nondegenerate, and let `2 < q < ∞`. Let `w` be a
Floer pair of pants in `B` of finite energy for the data at one parameter `p₀ ∈ O`, whose loops
converge uniformly to `y_r` along every end `r`.

Then `(p, u) ↦ (u - w, p)` is a homeomorphism from the space of the pairs of a parameter `p ∈ O` and
such a map `u` for the data at `p`, as a subspace of `P × C(S, V)`, onto the set of the
`(x, p) ∈ W^{1,q}_0(S, V) × P`, `x = (ξ, ξ_s, ξ_t)`, for which `p ∈ O` and `w + ξ` takes values in
`B` on `S` and solves the Floer equation of the data at `p` in the orthonormal frame almost
everywhere. -/
theorem exists_isEmbedding_floerPairOfPantsFamilySpace {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞) {p₀ : P} (hp₀ : p₀ ∈ O) {w : ℝ × ℝ → V}
    (hw : ∃ E, w ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ∃ Ψ : ω.floerPairOfPantsFamilySpace K J H B O y →
        W1p V thricePuncturedSphereReal cylindricalWeight q × P,
      IsEmbedding Ψ ∧ (∀ f, (Ψ f).2 = f.val.1) ∧
      (∀ f, ∀ z : thricePuncturedSphereReal,
        continuousValue q hasBoundedGeometry_cylindricalWeight (Ψ f).1 z = f.val.2 z - w z) ∧
      range Ψ = {r | r.2 ∈ O ∧ (∀ z ∈ thricePuncturedSphereReal,
          w z + continuousValue q hasBoundedGeometry_cylindricalWeight r.1 z ∈ B) ∧
        ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
          ω.floerConformalFamilyField hasBoundedGeometry_cylindricalWeight
            (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
            (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
            (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w r z = 0} := by
  have hS := isOpen_thricePuncturedSphereReal
  have hρ := hasBoundedGeometry_cylindricalWeight
  have hmem (f : ω.floerPairOfPantsFamilySpace K J H B O y) :=
    mem_floerPairOfPantsFamilySpace.1 f.property
  have hsm {p} (hp : p ∈ O) {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V}
      (hu : u ∈ ω.floerPairsOfPants (K p) (J p) H B E a) :=
    (contDiffOn_of_mem_floerPairsOfPants_family hKs hKt hJ hp hu).of_le one_le_two
  obtain ⟨Ψ, hΨ, hΨj⟩ := exists_continuous_ae_eq_orthonormalJet_sub_family hO hKH hH hB hJt hJeq hL
    hnd hKs hKt hJ hqt hp₀ hw hwy
  obtain ⟨E, hw⟩ := hw
  have hev (f) (z : thricePuncturedSphereReal) :
      continuousValue q hρ (Ψ f) z = f.val.2 z - w z := by
    obtain ⟨u, hfu, ⟨E', hu⟩, -⟩ := mem_floerPairOfPantsSpace.1 (hmem f).2
    rw [hfu]
    exact eqOn_continuousValue_of_ae_eq hρ hq hqt
      ((hsm (hmem f).1 hu).sub (hsm hp₀ hw)).continuousOn
      ((hΨj f u hfu).mono fun z hz ↦ by rw [hz, orthonormalJet_apply, Pi.sub_apply]) z.property
  obtain ⟨G, hG, hGx⟩ :=
    exists_continuous_forall_apply_eq_add_continuousValue q (hsm hp₀ hw).continuousOn
  refine ⟨fun f ↦ (Ψ f, f.val.1), .of_comp
    (hΨ.prodMk (continuous_fst.comp continuous_subtypeVal))
    (continuous_snd.prodMk (hG.comp continuous_fst)) ?_, fun _ ↦ rfl, hev,
    Subset.antisymm ?_ fun ⟨x, p⟩ ⟨hp, hxB, hx⟩ ↦ ?_⟩
  · convert IsEmbedding.subtypeVal using 1
    exact funext fun f ↦ Prod.ext rfl (ContinuousMap.ext fun z ↦ by simp [hGx, hev])
  · rintro _ ⟨f, rfl⟩
    obtain ⟨u, hfu, ⟨E', hu⟩, -⟩ := mem_floerPairOfPantsSpace.1 (hmem f).2
    refine ⟨(hmem f).1, fun z hz ↦ ?_, ?_⟩
    · rw [hev f ⟨z, hz⟩, add_sub_cancel]
      exact apply_mem_of_mem_floerPairOfPantsSpace (hmem f).2 _
    · simp only [floerConformalFamilyField_def]
      exact ae_floerConformal_add_of_floerOperator_eq_zero hρ hq hqt
        (fun z hz ↦ ((hsm hp₀ hw).contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero)
        (fun z hz ↦ ((hsm (hmem f).1 hu).contDiffAt (hS.mem_nhds hz)).differentiableAt
          one_ne_zero)
        (fun z hz ↦ (ω.floerOperator_eq_zero_iff _ _ _ u z).2
          (isComplexLinearMap_of_mem_floerPairsOfPants hu hz)) (hΨj f u hfu)
  · -- A weak solution `w + ξ` is a Floer pair of pants with the same ends.
    obtain ⟨⟨E', hu⟩, huy⟩ := exists_add_continuousValue_mem_floerPairsOfPants_family hKH hH hB hJt
      hJeq hL hnd hKs hKt hJ hq hqt hp₀ hp hw hwy hxB hx
    refine ⟨⟨(p, G x), mem_floerPairOfPantsFamilySpace.2 ⟨hp,
      (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq (hGx x)).2 ⟨⟨E', hu⟩, huy⟩⟩⟩, Prod.ext
        (Subtype.ext (Lp.ext ?_)) rfl⟩
    have hξ : ContDiffOn ℝ 1 (continuousValue q hρ x) thricePuncturedSphereReal :=
      ((hsm hp hu).sub (hsm hp₀ hw)).congr fun z _ ↦ (add_sub_cancel_left (w z) _).symm
    refine (hΨj _ (fun z ↦ w z + continuousValue q hρ x z) (hGx x)).trans (.trans (.of_eq ?_)
      (ae_eq_orthonormalJet_continuousValue hρ hq hqt hξ).symm)
    exact congrArg _ (funext fun z ↦ add_sub_cancel_left (w z) _)

end TauCeti.SymplecticForm
