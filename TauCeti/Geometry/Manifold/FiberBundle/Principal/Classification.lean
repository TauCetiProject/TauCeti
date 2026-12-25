/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.GroupCocycle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
public import TauCeti.Geometry.Manifold.NonabelianCechH1
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# The classification of principal bundles by nonabelian Čech `H¹`

Let `G` be a `C^n` Lie group and let `U : ι → Set B` be an open cover of a manifold `B`. The
nonabelian Čech `H¹` of `U`, `TauCeti.NonabelianCechH1 IB IG n G U`, is the set of `C^n` cocycles
`c i j : B → G` (`TauCeti.IsContMDiffGroupCocycle`) modulo `C^n` coboundaries
(`TauCeti.IsContMDiffCohomologous`); it is defined in `TauCeti.Geometry.Manifold.NonabelianCechH1`.

For an open cover with a chosen chart at each point, this set classifies the principal bundles
glued from cocycles:

* `TauCeti.NonabelianCechH1.mk_eq_mk_iff_exists_equivariant`: the principal bundles glued from two
  `C^n` cocycles are isomorphic, by a `G`-equivariant isomorphism over `B` which is `C^n` for the
  charts through the fibre, exactly when the cocycles have the same class. In chart `i`, a bundle
  map is left multiplication by a `C^n` function `k i`, and the cocycles satisfy
  `c' i j = k j * c i j * (k i)⁻¹` (`TauCeti.IsContMDiffCohomologous.of_equivariant`); conversely
  cohomologous cocycles glue to isomorphic bundles by `TauCeti.diffeomorphOfCohomologous`.
* `TauCeti.NonabelianCechH1.mk_eq_one_iff_exists_section`: a cocycle has trivial class exactly when
  its glued bundle has a global `C^n` section, that is, when the glued bundle is trivial.

Every principal bundle arises in this way. For a family `e i` of trivializations of the atlas of a
`C^n` principal bundle `P` whose base sets contain the members `U i` of a cover, the transition
functions `(e i).coordChange (e j) b 1` form a `C^n` cocycle on `U`
(`TauCeti.isContMDiffGroupCocycle_coordChange`), and when the `U i` are open and cover `B` the
bundle glued from it is equivariantly and `C^n`-isomorphic to `P`
(`TauCeti.exists_equivariant_fiberBundleCoreOfGroupCocycle_coordChange`). Hence two principal
bundles trivialized over the members of the same open cover are isomorphic exactly when their
transition cocycles have the same class in the nonabelian Čech `H¹` of the cover
(`TauCeti.NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant`), and a
principal bundle has a global `C^n` section exactly when the class of its transition cocycle is the
base point (`TauCeti.NonabelianCechH1.mk_coordChange_eq_one_iff_exists_section`).

The base sets need only contain the members of the cover, so the atlas of a bundle need not be
indexed by the cover: any cover each of whose members lies in the base set of some trivialization
of the atlas will do. The class of the transition cocycle is then an invariant of the bundle. It
does not depend on the chosen trivializations: two families of trivializations of `P` over the
members of `U` have cohomologous transition cocycles, the `0`-cochain being the transition functions
`(e' i).coordChange (e i) b 1` between them
(`TauCeti.isContMDiffCohomologous_coordChange`,
`TauCeti.NonabelianCechH1.mk_coordChange_eq_mk_coordChange`). And it is compatible with
refinement: for a refinement `V k ⊆ U (τ k)`, the refinement map sends the class of `P` on `U` to
its class on `V`, computed from any family of trivializations over the members of `V`
(`TauCeti.NonabelianCechH1.refine_mk_coordChange`).

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.2 and Corollary 10.8 (principal bundles are described by cocycles, and isomorphic bundles by
  cohomologous cocycles).
* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §2–§3 (coordinate
  bundles, equivalence of coordinate bundles, and the construction from coordinate transformations).
-/

public section

open Bundle Filter MulOpposite Set
open TauCeti.ManifoldTotalSpace
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {n : ℕ∞ω}
  {ι B G : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]

/-! ### Classification of glued principal bundles -/

section Glued

/-! The fibres of the bundle glued from a `G`-valued cocycle are type synonyms of `G`, with `G`
acting on the right by right multiplication. Maps between the fibres of two glued bundles are
therefore stated as families `B → G → G`, and `G`-equivariance reads `φ b (p * g) = φ b p * g`. -/

-- `ContinuousMul G` follows from `LieGroup IG n G`; it is assumed to state the glued bundles.
variable [LieGroup IG n G] [ContinuousMul G] {U : ι → Set B} (hU : ∀ i, IsOpen (U i))
  (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b)) {c c' : ι → ι → B → G}
  (hc : IsContMDiffGroupCocycle IB IG n U c) (hc' : IsContMDiffGroupCocycle IB IG n U c')

/-- **Bundle maps change cocycles by coboundaries.** A fibrewise `G`-equivariant map between the
principal bundles glued from the `C^n` cocycles `c` and `c'` on the same cover, which is `C^n` for
the charts through the fibre, exhibits `c` and `c'` as `C^n`-cohomologous. -/
theorem IsContMDiffCohomologous.of_equivariant (φ : B → G → G)
    (hφ : ∀ b p g, φ b (p * g) = φ b p * g)
    (hφs : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G)
        (E := (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex
          hc.continuousOn).Fiber)
        (E' := (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex
          hc'.continuousOn).Fiber) φ)) :
    IsContMDiffCohomologous IB IG n U c c' := by
  let Z := fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn
  let Z' := fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex hc'.continuousOn
  have := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle n IB IG G U c hc.mul_eq hU indexAt
    hindex hc.continuousOn hc.contMDiffOn
  have := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle n IB IG G U c' hc'.mul_eq hU indexAt
    hindex hc'.continuousOn hc'.contMDiffOn
  -- An equivariant map of fibres is left multiplication by the image of `1`.
  have hφ1 (b : B) (v : G) : φ b v = φ b 1 * v := by
    simpa using hφ b 1 v
  -- The fibre coordinate in chart `i` of the image of the point with chart-`i` coordinate `1`.
  set k : ι → B → G := fun i b ↦ (Z'.localTriv i ((homeomorph G Z'.Fiber).symm
    (fiberwiseMap (E := Z.Fiber) (E' := Z'.Fiber) φ
      (homeomorph G Z.Fiber ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1)))))).2
    with hk_def
  have hk (i : ι) : ContMDiffOn IB IG n (k i) (U i) := by
    have : MemTrivializationAtlas (Z.localTriv i) := ⟨mem_range_self i⟩
    have : MemTrivializationAtlas (Z'.localTriv i) := ⟨mem_range_self i⟩
    have h₁ : ContMDiffOn IB (IB.prod IG) n
        (fun b ↦ homeomorph G Z.Fiber ((Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1)))
        (U i) :=
      (contMDiffOn_trivialization_symm (Z.localTriv i)).comp
        (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun b hb ↦
          (Z.localTriv i).mem_target.2 (by simpa [Z] using hb)
    exact contMDiffOn_trivialization_snd_comp (Z'.localTriv i) (hφs.comp_contMDiffOn h₁)
      fun b hb ↦ by
        simpa [Z, Z', fiberwiseMap_homeomorph (E := Z.Fiber) (E' := Z'.Fiber) φ] using hb
  have hk_eq (i : ι) (b : B) : k i b = c' (indexAt b) i b * φ b 1 * c i (indexAt b) b := by
    simp only [hk_def, FiberBundleCore.localTriv_symm_apply, Homeomorph.symm_apply_apply,
      fiberwiseMap_homeomorph (E := Z.Fiber) (E' := Z'.Fiber) φ, FiberBundleCore.localTriv_apply,
      Z, Z', fiberBundleCoreOfGroupCocycle_coordChange, fiberBundleCoreOfGroupCocycle_indexAt]
    rw [hφ1 b]
    simp [smul_eq_mul, mul_assoc]
  refine isContMDiffCohomologous_iff.2
    ⟨fun i b ↦ (k i b)⁻¹, fun i ↦ (hk i).inv, fun i j b hb ↦ ?_⟩
  have h1 : c i (indexAt b) b = c j (indexAt b) b * c i j b :=
    (hc.mul_eq _ _ _ b ⟨hb, hindex b⟩).symm
  have h2 : c' i j b = c' (indexAt b) j b * (c' (indexAt b) i b)⁻¹ :=
    hc'.eq_mul_inv ⟨⟨hindex b, hb.1⟩, hb.2⟩
  simp only [inv_inv, hk_eq, h1, h2]
  group

/-- **Cohomologous cocycles glue to isomorphic principal bundles.** If the `C^n` cocycles `c` and
`c'` are `C^n`-cohomologous through `h`, the fibrewise left multiplications by
`(h (indexAt b) b)⁻¹` form a `G`-equivariant isomorphism of the glued principal bundles which is
`C^n` for the charts through the fibre. -/
theorem IsContMDiffCohomologous.exists_equivariant (h : IsContMDiffCohomologous IB IG n U c c') :
    ∃ e : B → G ≃ G, (∀ b p g, e b (p * g) = e b p * g) ∧
      ContMDiff (IB.prod IG) (IB.prod IG) n
        (fiberwiseMap (F := G) (F' := G)
          (E := (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex
            hc.continuousOn).Fiber)
          (E' := (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex
            hc'.continuousOn).Fiber) fun b ↦ e b) := by
  let Z := fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn
  let Z' := fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex hc'.continuousOn
  obtain ⟨h, hh, hcc'⟩ := isContMDiffCohomologous_iff.1 h
  refine ⟨fun b ↦ Equiv.mulLeft (h (indexAt b) b)⁻¹, fun b p g ↦ (mul_assoc _ p g).symm, ?_⟩
  -- The fibrewise left multiplications are the diffeomorphism glued from `h`.
  refine (diffeomorphOfCohomologous IG c' hc'.mul_eq hc'.continuousOn h hh hcc').contMDiff.congr
    fun x ↦ ?_
  obtain ⟨⟨b, v⟩, rfl⟩ := (homeomorph G Z.Fiber).surjective x
  simp only [Equiv.coe_mulLeft]
  rw [fiberwiseMap_homeomorph (E := Z.Fiber) (E' := Z'.Fiber)
    fun b (v : G) ↦ (h (indexAt b) b)⁻¹ * v]
  -- The glued diffeomorphism acts by `(h (indexAt b) b)⁻¹ • v`, which is left multiplication.
  exact (diffeomorphOfCohomologous_apply (F := G) c' hc'.mul_eq hc'.continuousOn h hh hcc' b v).symm

/-- **Nonabelian Čech `H¹` classifies the glued principal bundles.** The principal bundles glued
from two `C^n` cocycles on the same cover are isomorphic, by a `G`-equivariant isomorphism over
the base which is `C^n` for the charts through the fibre, exactly when the cocycles have the same
class in the nonabelian Čech `H¹`. Such an isomorphism is a diffeomorphism of total spaces by
`TauCeti.PrincipalBundle.diffeomorphOfEquivariant`. -/
theorem NonabelianCechH1.mk_eq_mk_iff_exists_equivariant :
    mk c hc = mk c' hc' ↔
      ∃ e : B → G ≃ G, (∀ b p g, e b (p * g) = e b p * g) ∧
        ContMDiff (IB.prod IG) (IB.prod IG) n
          (fiberwiseMap (F := G) (F' := G)
            (E := (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex
              hc.continuousOn).Fiber)
            (E' := (fiberBundleCoreOfGroupCocycle U c' hc'.mul_eq G hU indexAt hindex
              hc'.continuousOn).Fiber) fun b ↦ e b) :=
  ⟨fun h ↦ (mk_eq_mk_iff.1 h).exists_equivariant hU indexAt hindex hc hc', fun ⟨e, he, hes⟩ ↦
    mk_eq_mk_iff.2 (.of_equivariant hU indexAt hindex hc hc' (fun b ↦ e b) he hes)⟩

/-- **A cocycle has trivial class exactly when its glued bundle has a smooth section.** The class
of a `C^n` cocycle `c` in the nonabelian Čech `H¹` is the base point exactly when the principal
bundle glued from `c` has a global section `b ↦ ⟨b, s b⟩` which is `C^n` for the charts through
the fibre. -/
theorem NonabelianCechH1.mk_eq_one_iff_exists_section :
    mk c hc = 1 ↔ ∃ s : B → G, ContMDiff IB (IB.prod IG) n fun b ↦
      homeomorph G (fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex
        hc.continuousOn).Fiber ⟨b, s b⟩ := by
  let Z := fiberBundleCoreOfGroupCocycle U c hc.mul_eq G hU indexAt hindex hc.continuousOn
  rw [mk_eq_one_iff]
  constructor
  · rintro ⟨h, hh, hch⟩
    refine ⟨fun b ↦ (h (indexAt b) b)⁻¹, fun b₀ ↦ ?_⟩
    refine ManifoldTotalSpace.contMDiffAt_iff.2 ⟨contMDiffAt_id, ?_⟩
    -- Near `b₀`, the section has coordinate `(h (indexAt b₀) b)⁻¹` in the chart at `b₀`.
    refine ((hh (indexAt b₀)).contMDiffAt ((hU _).mem_nhds (hindex b₀))).inv.congr_of_eventuallyEq
      ?_
    filter_upwards [(hU _).mem_nhds (hindex b₀)] with b hb
    simp [hch _ _ b ⟨hindex b, hb⟩]
  · rintro ⟨s, hs⟩
    have := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle n IB IG G U c hc.mul_eq hU indexAt
      hindex hc.continuousOn hc.contMDiffOn
    -- The fibre coordinate of the section in chart `i`.
    set k : ι → B → G := fun i b ↦ (Z.localTriv i ⟨b, s b⟩).2 with hk_def
    have hk (i : ι) : ContMDiffOn IB IG n (k i) (U i) := by
      have : MemTrivializationAtlas (Z.localTriv i) := ⟨mem_range_self i⟩
      have h₁ := contMDiffOn_trivialization_snd_comp (Z.localTriv i) hs.contMDiffOn
        fun b hb ↦ by simpa [Z] using hb
      simp only [Z, Homeomorph.symm_apply_apply] at h₁
      exact h₁
    refine ⟨fun i b ↦ (k i b)⁻¹, fun i ↦ (hk i).inv, fun i j b hb ↦ ?_⟩
    have h1 : c i j b = c (indexAt b) j b * (c (indexAt b) i b)⁻¹ :=
      hc.eq_mul_inv ⟨⟨hindex b, hb.1⟩, hb.2⟩
    simp only [hk_def, inv_inv, FiberBundleCore.localTriv_apply, Z,
      fiberBundleCoreOfGroupCocycle_coordChange, fiberBundleCoreOfGroupCocycle_indexAt, smul_eq_mul,
      h1]
    group

end Glued

/-! ### The transition cocycle of a principal bundle -/

section Transition

variable {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle n G P IB IG]
  (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)] {U : ι → Set B}
  (heU : ∀ i, U i ⊆ (e i).baseSet)

include heU

variable (IB IG n) in
/-- **The transition functions of a principal bundle form a cocycle.** For a family `e i` of
trivializations of the atlas of a `C^n` principal bundle whose base sets contain the members `U i`
of a cover, the transition functions `(i, j, b) ↦ (e i).coordChange (e j) b 1` are a `C^n` cocycle
on `U`. By `Bundle.Trivialization.coordChange_eq_mul` they determine all coordinate changes:
`(e i).coordChange (e j) b g = (e i).coordChange (e j) b 1 * g`. -/
theorem isContMDiffGroupCocycle_coordChange :
    IsContMDiffGroupCocycle IB IG n U fun i j b ↦ (e i).coordChange (e j) b 1 where
  mul_eq i j k _ hb :=
    (e i).coordChange_one_mul_coordChange_one (e j) (e k) (heU i hb.1.1) (heU j hb.1.2)
      (heU k hb.2)
  contMDiffOn i j := (ContMDiffFiberBundle.contMDiffOn_coordChange_apply (e i) (e j) 1).mono
    fun _ hb ↦ ⟨heU i hb.1, heU j hb.2⟩

section Independence

variable (e' : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e' i)]
  (he'U : ∀ i, U i ⊆ (e' i).baseSet)

include he'U

variable (IB IG n) in
/-- **The transition cocycle does not depend on the trivializations.** Two families `e i` and
`e' i` of trivializations of the atlas of the same `C^n` principal bundle over the members of a
cover `U` have `C^n`-cohomologous transition cocycles: the `0`-cochain is the family of transition
functions `b ↦ (e' i).coordChange (e i) b 1` from the charts `e' i` to the charts `e i`. -/
theorem isContMDiffCohomologous_coordChange :
    IsContMDiffCohomologous IB IG n U (fun i j b ↦ (e i).coordChange (e j) b 1)
      fun i j b ↦ (e' i).coordChange (e' j) b 1 := by
  refine isContMDiffCohomologous_iff.2
    ⟨fun i b ↦ (e' i).coordChange (e i) b 1, fun i ↦ ?_, fun i j b hb ↦ ?_⟩
  · exact (ContMDiffFiberBundle.contMDiffOn_coordChange_apply (e' i) (e i) 1).mono
      fun _ hb ↦ ⟨he'U i hb, heU i hb⟩
  rw [(e' j).coordChange_one_inv (e j) (he'U j hb.2) (heU j hb.2), mul_assoc,
    (e' i).coordChange_one_mul_coordChange_one (e i) (e j) (he'U i hb.1) (heU i hb.1) (heU j hb.2),
    (e' i).coordChange_one_mul_coordChange_one (e j) (e' j) (he'U i hb.1) (heU j hb.2)
      (he'U j hb.2)]

/-- **The class of the transition cocycle does not depend on the trivializations.** Two families
of trivializations of the atlas of the same `C^n` principal bundle over the members of a cover `U`
give transition cocycles with the same class in the nonabelian Čech `H¹` of `U`. -/
theorem NonabelianCechH1.mk_coordChange_eq_mk_coordChange [LieGroup IG n G] :
    mk (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n e heU) =
      mk (fun i j b ↦ (e' i).coordChange (e' j) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n e' he'U) :=
  mk_eq_mk_iff.2 (isContMDiffCohomologous_coordChange IB IG n e heU e' he'U)

end Independence

/-- **Refinement maps transition classes to transition classes.** Let `e i` be trivializations of
the atlas of a `C^n` principal bundle over the members of a cover `U`, and `f k` trivializations
of its atlas over the members of a cover `V` refining `U` along `V k ⊆ U (τ k)`. The refinement
map sends the class of the transition cocycle of `e` on `U` to the class of the transition cocycle
of `f` on `V`. -/
theorem NonabelianCechH1.refine_mk_coordChange [LieGroup IG n G] {κ : Type*}
    {V : κ → Set B} (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (f : κ → Trivialization G (π G P))
    [∀ k, MemTrivializationAtlas (f k)] (hfV : ∀ k, V k ⊆ (f k).baseSet) :
    refine τ hτ (mk (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n e heU)) =
      mk (fun k l b ↦ (f k).coordChange (f l) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n f hfV) := by
  rw [refine_mk]
  exact mk_coordChange_eq_mk_coordChange (fun k ↦ e (τ k)) (fun k ↦ (hτ k).trans (heU (τ k))) f
    hfV

variable [LieGroup IG n G] [ContinuousMul G] (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι)
  (hindex : ∀ b, b ∈ U (indexAt b))

/-- **A principal bundle is glued from its transition cocycle.** For a family `e i` of
trivializations of the atlas of a `C^n` principal bundle `P` over the members `U i` of an open
cover of `B`, the map sending the point with fibre coordinate `v` in chart `indexAt b` of the
bundle glued from the transition cocycle to `(e (indexAt b)).symm b v` is a `G`-equivariant
isomorphism onto `P`, which is `C^n` for the charts through the fibre. -/
theorem exists_equivariant_fiberBundleCoreOfGroupCocycle_coordChange :
    ∃ ψ : ∀ b, G ≃ P b, (∀ b v g, ψ b (v * g) = op g • ψ b v) ∧
      ContMDiff (IB.prod IG) (IB.prod IG) n
        (fiberwiseMap (F := G) (F' := G)
          (E := (fiberBundleCoreOfGroupCocycle U (fun i j b ↦ (e i).coordChange (e j) b 1)
            (isContMDiffGroupCocycle_coordChange IB IG n e heU).mul_eq G hU indexAt hindex
            (isContMDiffGroupCocycle_coordChange IB IG n e heU).continuousOn).Fiber)
          (E' := P) fun b ↦ ψ b) := by
  have hcoc := isContMDiffGroupCocycle_coordChange IB IG n e heU
  have hindex' (b : B) : b ∈ (e (indexAt b)).baseSet := heU _ (hindex b)
  let Z := fiberBundleCoreOfGroupCocycle U (fun i j b ↦ (e i).coordChange (e j) b 1) hcoc.mul_eq G
    hU indexAt hindex hcoc.continuousOn
  have := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle n IB IG G _ _ hcoc.mul_eq hU indexAt
    hindex hcoc.continuousOn hcoc.contMDiffOn
  have := nonempty_fiber_of_nonempty G P
  -- The fibre equivalence given by the chart chosen at each base point.
  refine ⟨fun b ↦ ((e (indexAt b)).equivAt b (hindex' b)).symm, fun b v g ↦ ?_, fun x ↦ ?_⟩
  · simp only [Trivialization.equivAt_symm_apply, (e (indexAt b)).symm_apply_mul (hindex' b)]
  obtain ⟨⟨b₀, v₀⟩, rfl⟩ := (homeomorph G Z.Fiber).surjective x
  set β := indexAt b₀
  have : MemTrivializationAtlas (Z.localTriv β) := ⟨mem_range_self β⟩
  -- Near `b₀`, the map reads `(e β)⁻¹ ∘ (chart β of the glued bundle)`.
  have hsmooth : ContMDiffOn (IB.prod IG) (IB.prod IG) n
      (fun y ↦ homeomorph G P ((e β).toOpenPartialHomeomorph.symm
        (Z.localTriv β ((homeomorph G Z.Fiber).symm y))))
      ((homeomorph G Z.Fiber).symm ⁻¹' (Z.localTriv β).source) :=
    (contMDiffOn_trivialization_symm (e β)).comp (contMDiffOn_trivialization (Z.localTriv β))
      fun y hy ↦ (e β).mem_target.2 (heU β (by simpa [Z] using hy))
  have hopen : IsOpen ((homeomorph G Z.Fiber).symm ⁻¹' (Z.localTriv β).source) :=
    (Z.localTriv β).open_source.preimage (homeomorph G Z.Fiber).symm.continuous
  refine (hsmooth.contMDiffAt (hopen.mem_nhds (by simpa [Z] using hindex b₀))).congr_of_eventuallyEq
    (eventually_of_mem (hopen.mem_nhds (by simpa [Z] using hindex b₀)) fun y hy ↦ ?_)
  -- The fibres of the glued bundle are `G`.
  obtain ⟨⟨b, (v : G)⟩, rfl⟩ := (homeomorph G Z.Fiber).surjective y
  simp only [mem_preimage, Homeomorph.symm_apply_apply, FiberBundleCore.mem_localTriv_source, Z,
    fiberBundleCoreOfGroupCocycle_localTriv_baseSet] at hy
  replace hy := heU β hy
  have hα := hindex' b
  -- The glued chart `β` reads `(e α).coordChange (e β) b v`, which `(e β)⁻¹` sends to `(e α)⁻¹ v`.
  rw [fiberwiseMap_homeomorph (E := Z.Fiber) (E' := P)
    fun b ↦ ((e (indexAt b)).equivAt b (hindex' b)).symm]
  simp only [Homeomorph.symm_apply_apply, FiberBundleCore.localTriv_apply, Z,
    fiberBundleCoreOfGroupCocycle_coordChange, fiberBundleCoreOfGroupCocycle_indexAt, smul_eq_mul,
    ← (e (indexAt b)).coordChange_eq_mul (e β) hα hy,
    (e (indexAt b)).symm_mk_coordChange (e β) hα hy, Trivialization.equivAt_symm_apply]

variable {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle n G Q IB IG] (e' : ι → Trivialization G (π G Q))
  [∀ i, MemTrivializationAtlas (e' i)] (he'U : ∀ i, U i ⊆ (e' i).baseSet)

include hU in
omit indexAt hindex in
/-- **Nonabelian Čech `H¹` classifies principal bundles trivialized over a cover.** Let `P` and `Q`
be `C^n` principal `G`-bundles with families `e i` and `e' i` of trivializations of their atlases
over the members of the same open cover `U` of `B`. Then `P` and `Q` are isomorphic, by a
`G`-equivariant isomorphism over `B` which is `C^n` for the charts through the fibre, exactly when
their transition cocycles have the same class in the nonabelian Čech `H¹` of `U`. -/
theorem NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant
    (hcov : ∀ b, ∃ i, b ∈ U i) :
    mk (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n e heU) =
      mk (fun i j b ↦ (e' i).coordChange (e' j) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n e' he'U) ↔
      ∃ φ : ∀ b, P b ≃ Q b, (∀ b (g : G) p, φ b (op g • p) = op g • φ b p) ∧
        ContMDiff (IB.prod IG) (IB.prod IG) n (fiberwiseMap (F := G) (F' := G) fun b ↦ φ b) := by
  choose indexAt hindex using hcov
  have hcoc := isContMDiffGroupCocycle_coordChange IB IG n e heU
  have hcoc' := isContMDiffGroupCocycle_coordChange IB IG n e' he'U
  let Z := fiberBundleCoreOfGroupCocycle U _ hcoc.mul_eq G hU indexAt hindex hcoc.continuousOn
  let Z' := fiberBundleCoreOfGroupCocycle U _ hcoc'.mul_eq G hU indexAt hindex hcoc'.continuousOn
  -- Both bundles are glued from their transition cocycles.
  obtain ⟨ψ, hψ, hψs⟩ :=
    exists_equivariant_fiberBundleCoreOfGroupCocycle_coordChange (IB := IB) (IG := IG) (n := n) e
      heU hU indexAt hindex
  obtain ⟨ψ', hψ', hψ's⟩ :=
    exists_equivariant_fiberBundleCoreOfGroupCocycle_coordChange (IB := IB) (IG := IG) (n := n) e'
      he'U hU indexAt hindex
  have hψinv : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) (E := P) (E' := Z.Fiber) fun b ↦ (ψ b).symm) :=
    PrincipalBundle.contMDiff_symm_of_equivariant (P := Z.Fiber) (fun b ↦ ψ b)
      (fun b g p ↦ hψ b p g) hψs
  have hψ'inv : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) (E := Q) (E' := Z'.Fiber) fun b ↦ (ψ' b).symm) :=
    PrincipalBundle.contMDiff_symm_of_equivariant (P := Z'.Fiber) (fun b ↦ ψ' b)
      (fun b g p ↦ hψ' b p g) hψ's
  -- The inverses of `ψ` and `ψ'` are equivariant too.
  have hψsymm (b : B) := (ψ b).symm_op_smul_of_equivariant (hψ b)
  have hψ'symm (b : B) := (ψ' b).symm_op_smul_of_equivariant (hψ' b)
  rw [mk_eq_mk_iff_exists_equivariant hU indexAt hindex]
  constructor
  · rintro ⟨χ, hχ, hχs⟩
    refine ⟨fun b ↦ (ψ b).symm.trans ((χ b).trans (ψ' b)), fun b g p ↦ ?_, ?_⟩
    · simp [hψsymm, hχ, hψ']
    · exact hψ's.fiberwiseMap_comp (hχs.fiberwiseMap_comp hψinv)
  · rintro ⟨φ, hφ, hφs⟩
    refine ⟨fun b ↦ (ψ b).trans ((φ b).trans (ψ' b).symm), fun b p g ↦ ?_, ?_⟩
    · simp [hψ, hφ, hψ'symm]
    · exact hψ'inv.fiberwiseMap_comp (hφs.fiberwiseMap_comp hψs)

include hU in
omit indexAt hindex in
/-- **A principal bundle has a smooth section exactly when its transition class is trivial.** Let
`e i` be trivializations of the atlas of a `C^n` principal `G`-bundle `P` over the members of an
open cover `U` of `B`. The class of their transition cocycle in the nonabelian Čech `H¹` of `U` is
the base point exactly when `P` has a global section which is `C^n` for the charts through the
fibre. -/
theorem NonabelianCechH1.mk_coordChange_eq_one_iff_exists_section
    (hcov : ∀ b, ∃ i, b ∈ U i) :
    mk (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n e heU) = 1 ↔
      ∃ s : ∀ b, P b, ContMDiff IB (IB.prod IG) n fun b ↦ homeomorph G P ⟨b, s b⟩ := by
  choose indexAt hindex using hcov
  have hcoc := isContMDiffGroupCocycle_coordChange IB IG n e heU
  let Z := fiberBundleCoreOfGroupCocycle U _ hcoc.mul_eq G hU indexAt hindex hcoc.continuousOn
  -- `P` is equivariantly isomorphic to the bundle glued from its transition cocycle.
  obtain ⟨ψ, hψ, hψs⟩ :=
    exists_equivariant_fiberBundleCoreOfGroupCocycle_coordChange (IB := IB) (IG := IG) (n := n) e
      heU hU indexAt hindex
  have hψinv : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) (E := P) (E' := Z.Fiber) fun b ↦ (ψ b).symm) :=
    PrincipalBundle.contMDiff_symm_of_equivariant (P := Z.Fiber) (fun b ↦ ψ b)
      (fun b g p ↦ hψ b p g) hψs
  rw [mk_eq_one_iff_exists_section hU indexAt hindex]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun b ↦ ψ b (s b), (hψs.comp hs).congr fun b ↦ ?_⟩
    exact (fiberwiseMap_homeomorph (E := Z.Fiber) (E' := P) (fun b ↦ ψ b) ⟨b, s b⟩).symm
  · rintro ⟨s, hs⟩
    refine ⟨fun b ↦ (ψ b).symm (s b), (hψinv.comp hs).congr fun b ↦ ?_⟩
    exact (fiberwiseMap_homeomorph (E := P) (E' := Z.Fiber) (fun b ↦ (ψ b).symm) ⟨b, s b⟩).symm

end Transition

end TauCeti
