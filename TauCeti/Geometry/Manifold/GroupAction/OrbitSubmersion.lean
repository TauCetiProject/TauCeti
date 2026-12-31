/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic

import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Lie.Submersion
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Orbit submersions along a homomorphism of Lie groups

Let `χ : G' → G` be a surjective homomorphism of Lie groups with kernel `L`, let `G'` act on a
manifold `M` and `G` on a manifold `P`. A map `F : M → P` is an **orbit submersion along `χ`** when
it is a submersion with `F (g • q) = χ g • F q` whose fibres are the orbits of `L`, and `L` acts
freely and properly on `M`. So `F` identifies `M / L` with the open subset `F(M)` of `P`, compatibly
with the actions of `G = G' / L`. The map `F` is not assumed to be surjective, so that the tubes of
the slice theorem are included.

Actions related in this way have the same orbit spaces, at least over `F(M)`: for every normal
subgroup `N` of `G`, the map `F` induces an open embedding of `M / χ⁻¹(N)` into `P / N`. A structure
on `P / N` can therefore be presented by either action. This is how presentations of one orbifold by
different groups are compared.

## Main definitions

* `TauCeti.IsOrbitSubmersion`: orbit submersions along a homomorphism.
* `TauCeti.IsOrbitSubmersion.quotientMap`: the induced map `M / χ⁻¹(N) → P / N`.
* `TauCeti.IsOrbitSubmersion.quotientHomeomorph`: the induced homeomorphism `M / χ⁻¹(N) ≃ₜ P / N`
  when `F` is surjective.
* `TauCeti.IsOrbitSubmersion.stabilizerEquiv`: `χ` identifies the stabilizers of `q` in `χ⁻¹(N)` and
  of `F q` in `N`.

## Main results

* `TauCeti.IsOrbitSubmersion.isOpenEmbedding_quotientMap`: the induced maps of orbit spaces are open
  embeddings.
* `TauCeti.IsOrbitSubmersion.mfderiv_fundamental`: `dF` sends `ξ_M` to `(dχ ξ)_P`.
* `TauCeti.IsOrbitSubmersion.ker_mfderiv`: the vertical directions of `F` are the directions `ξ_M`
  with `dχ ξ = 0`.
* `TauCeti.IsOrbitSubmersion.comap_mfderiv_map_eval`: the preimage under `dF` of the orbit
  directions of a subspace `𝔫` of `𝔤` is the space of orbit directions of `dχ⁻¹(𝔫)`.
* `TauCeti.IsOrbitSubmersion.finrank_add_finrank`: `dim M + dim G = dim P + dim G'`.
* `TauCeti.IsOrbitSubmersion.isSubmersion_hom`: the homomorphism `χ` is a submersion.
* `TauCeti.IsOrbitSubmersion.properSMul_comap`,
  `TauCeti.IsOrbitSubmersion.properSMul_of_surjective`: `N` acts properly on `P` if and only if
  `χ⁻¹(N)` acts properly on `M`, when `F` is surjective.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4 (Morita equivalence of
  Lie groupoids; an orbit submersion onto `P` gives one of the action groupoids).
-/

public section

open Function Manifold Module MulAction Set Topology
open scoped ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G' M]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [MulAction G P]

variable (I' I IM IP) in
/-- **Orbit submersions along a homomorphism.** Let `χ : G' → G` be a homomorphism of Lie groups
which is a surjective submersion. A map `F : M → P` from a manifold with an action of `G'` to one
with an action of `G` is an orbit submersion along `χ` when it is an equivariant submersion along
`χ` whose fibres are the orbits of the kernel of `χ`, which acts freely and properly on `M`. -/
structure IsOrbitSubmersion (χ : G' →* G) (F : M → P) : Prop where
  /-- The homomorphism is smooth. -/
  contMDiff_hom : ContMDiff I' I ∞ χ
  /-- The homomorphism is surjective. -/
  surjective_hom : Surjective χ
  /-- The homomorphism is a submersion. For second countable `G'` this follows from
  surjectivity. -/
  surjective_groupLieAlgebraMap : Surjective (χ.groupLieAlgebraMap I' I)
  /-- The map is a submersion. -/
  isSubmersion : IsSubmersion IM IP ∞ F
  /-- The map is equivariant. -/
  map_smul (g : G') (q : M) : F (g • q) = χ g • F q
  /-- The points of a fibre lie on one orbit of the kernel. -/
  exists_smul_eq {q q' : M} (h : F q = F q') : ∃ g ∈ χ.ker, g • q = q'
  /-- The kernel acts freely. -/
  eq_one_of_smul_eq {g : G'} (hg : g ∈ χ.ker) {q : M} (h : g • q = q) : g = 1
  /-- The kernel acts properly. -/
  properSMul_ker : ProperSMul χ.ker M

namespace IsOrbitSubmersion

variable {χ : G' →* G} {F : M → P}

/-- Two points of the source of an orbit submersion have the same image exactly when they lie on one
orbit of the kernel. -/
theorem apply_eq_apply_iff (h : IsOrbitSubmersion I' I IM IP χ F) {q q' : M} :
    F q = F q' ↔ ∃ g ∈ χ.ker, g • q = q' :=
  ⟨h.exists_smul_eq, by
    rintro ⟨g, hg, rfl⟩
    rw [h.map_smul, MonoidHom.mem_ker.1 hg, one_smul]⟩

/-- For a subgroup `N` of `G`, the images of two points under an orbit submersion lie on one orbit
of `N` exactly when the points lie on one orbit of the preimage of `N`. -/
theorem exists_mem_smul_eq_iff (h : IsOrbitSubmersion I' I IM IP χ F) (N : Subgroup G) {q q' : M} :
    (∃ k ∈ N, k • F q = F q') ↔ ∃ g ∈ N.comap χ, g • q = q' := by
  constructor
  · rintro ⟨k, hk, hkq⟩
    obtain ⟨g, rfl⟩ := h.surjective_hom k
    -- `F (g • q) = F q'`, so `g • q` and `q'` differ by an element of the kernel.
    obtain ⟨l, hl, hlq⟩ := h.exists_smul_eq ((h.map_smul g q).trans hkq)
    refine ⟨l * g, ?_, (mul_smul l g q).trans hlq⟩
    rwa [Subgroup.mem_comap, map_mul, MonoidHom.mem_ker.1 hl, one_mul]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨χ g, hg, (h.map_smul g q).symm⟩

/-- The kernel of `χ` acts freely. -/
theorem isCancelSMul_ker (h : IsOrbitSubmersion I' I IM IP χ F) :
    IsCancelSMul χ.ker M :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun g _ hg ↦ Subtype.ext (h.eq_one_of_smul_eq g.property hg)

section Subgroup

variable {N : Subgroup G} {N' : Subgroup G'}

/-! ### Stabilizers -/

/-- **An orbit submersion identifies the stabilizers**: for a subgroup `N` of `G` with preimage
`N' = χ⁻¹(N)`, the homomorphism `χ` restricts to an isomorphism from the stabilizer of `q` in `N'`
to that of `F q` in `N`. -/
noncomputable def stabilizerEquiv (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N')
    (q : M) : stabilizer N' q ≃* stabilizer N (F q) :=
  have hmem (g : N') : χ g ∈ N := Subgroup.mem_comap.1 (hN ▸ g.property)
  MulEquiv.ofBijective
    (((χ.comp N'.subtype).codRestrict N hmem).comp (stabilizer N' q).subtype |>.codRestrict
      (stabilizer N (F q)) fun g ↦
        (h.map_smul (g.val : G') q).symm.trans (congrArg F (mem_stabilizer_iff.1 g.property))) <| by
    refine ⟨(injective_iff_map_eq_one _).2 fun g hg ↦ ?_, fun k ↦ ?_⟩
    · exact Subtype.ext (Subtype.ext (h.eq_one_of_smul_eq congr((($hg).val).val)
        (mem_stabilizer_iff.1 g.property)))
    · obtain ⟨g, hg⟩ := h.surjective_hom k.val
      -- `F (g • q) = F q`, so `l • g • q = q` for an element `l` of the kernel.
      obtain ⟨l, hl, hlq⟩ := h.exists_smul_eq (q := g • q) (q' := q) <|
        (h.map_smul g q).trans <| hg.symm ▸ mem_stabilizer_iff.1 k.property
      have hlg : χ (l * g) = k.val := by rw [map_mul, MonoidHom.mem_ker.1 hl, one_mul, hg]
      exact ⟨⟨⟨l * g, hN ▸ Subgroup.mem_comap.2 (hlg ▸ k.val.property)⟩,
        (mul_smul l g q).trans hlq⟩, Subtype.ext (Subtype.ext hlg)⟩

@[simp]
theorem coe_stabilizerEquiv (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N') (q : M)
    (g : stabilizer N' q) : ((h.stabilizerEquiv hN q g : N) : G) = χ (g : N') :=
  (rfl)

/-- The stabilizer of `F q` in `N` is trivial exactly when that of `q` in the preimage of `N` is. -/
theorem stabilizer_eq_bot_iff (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N') (q : M) :
    stabilizer N (F q) = ⊥ ↔ stabilizer N' q = ⊥ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← Subgroup.nontrivial_iff_ne_bot,
    ← Subgroup.nontrivial_iff_ne_bot]
  exact (h.stabilizerEquiv hN q).toEquiv.nontrivial_congr.symm

/-! ### The induced map of orbit spaces -/

/-- **The map of orbit spaces induced by an orbit submersion.** For a subgroup `N` of `G` with
preimage `N' = χ⁻¹(N)`, an orbit submersion `F : M → P` along `χ : G' → G` induces the map
`M / N' → P / N`, `[q] ↦ [F q]`. -/
def quotientMap (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N') :
    orbitRel.Quotient N' M → orbitRel.Quotient N P :=
  MulActionHom.orbitRelQuotientMap
    (σ := fun g : N' ↦ (⟨χ g, Subgroup.mem_comap.1 (hN ▸ g.property)⟩ : N))
    { toFun := F, map_smul' := fun g q ↦ h.map_smul g q }

@[simp]
theorem quotientMap_mk (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N') (q : M) :
    h.quotientMap hN (Quotient.mk _ q) = Quotient.mk _ (F q) :=
  MulActionHom.orbitRelQuotientMap_mk _ q

/-- The maps of orbit spaces induced by an orbit submersion are injective. -/
theorem quotientMap_injective (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N') :
    Injective (h.quotientMap hN) := by
  refine Quotient.mk_surjective.forall₂.2 fun q q' hq ↦ ?_
  rw [quotientMap_mk, quotientMap_mk] at hq
  obtain ⟨⟨n, hn⟩, hnq⟩ := orbitRel_apply.1 (Quotient.exact hq)
  obtain ⟨g, hg, hgq⟩ := (h.exists_mem_smul_eq_iff N).1 ⟨n, hn, hnq⟩
  exact Quotient.sound (orbitRel_apply.2 ⟨⟨g, hN ▸ hg⟩, hgq⟩)

/-- An orbit submersion onto `P` induces surjective maps of orbit spaces. -/
theorem quotientMap_surjective (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N')
    (hF : Surjective F) : Surjective (h.quotientMap hN) :=
  MulActionHom.orbitRelQuotientMap_surjective _ hF

/-- **An orbit submersion induces open embeddings of orbit spaces.** -/
theorem isOpenEmbedding_quotientMap [ContinuousConstSMul G P] [IM.Boundaryless]
    (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N') :
    IsOpenEmbedding (h.quotientMap hN) := by
  have : ContinuousConstSMul N P := ⟨fun n ↦ continuous_const_smul (n : G)⟩
  have hcomp : h.quotientMap hN ∘ Quotient.mk (orbitRel N' M) = Quotient.mk (orbitRel N P) ∘ F :=
    MulActionHom.orbitRelQuotientMap_comp_mk _
  refine .of_continuous_injective_isOpenMap
    (MulActionHom.continuous_orbitRelQuotientMap _ h.isSubmersion.contMDiff.continuous)
    (h.quotientMap_injective hN)
    (.of_comp (f := Quotient.mk (orbitRel N' M)) continuous_quotient_mk' Quotient.mk_surjective ?_)
  exact hcomp ▸ (isOpenMap_quotient_mk'_mul (Γ := N) (T := P)).comp h.isSubmersion.isOpenMap

/-- **A surjective orbit submersion identifies the orbit spaces** of `χ⁻¹(N)` and `N`. -/
noncomputable def quotientHomeomorph [ContinuousConstSMul G P] [IM.Boundaryless]
    (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N')
    (hF : Surjective F) :
    orbitRel.Quotient N' M ≃ₜ orbitRel.Quotient N P :=
  (h.isOpenEmbedding_quotientMap hN).toHomeomorphOfSurjective (h.quotientMap_surjective hN hF)

@[simp]
theorem coe_quotientHomeomorph [ContinuousConstSMul G P] [IM.Boundaryless]
    (h : IsOrbitSubmersion I' I IM IP χ F) (hN : N.comap χ = N')
    (hF : Surjective F) :
    ⇑(h.quotientHomeomorph hN hF) = h.quotientMap hN :=
  (rfl)

end Subgroup

/-! ### The differential of an orbit submersion -/

variable [LieGroup I' ∞ G'] [LieGroup I ∞ G] [ContMDiffSMul I' IM ∞ G' M] [ContMDiffSMul I IP ∞ G P]

/-- The differential of an orbit submersion sends the fundamental vector field of `ξ` to that of
`dχ ξ`. -/
theorem mfderiv_fundamental [CompleteSpace E'] [CompleteSpace EM] [CompleteSpace E]
    [CompleteSpace EP] [IsManifold IM ∞ M] [IsManifold IP ∞ P]
    (h : IsOrbitSubmersion I' I IM IP χ F) (ξ : GroupLieAlgebra I' G') (q : M) :
    mfderiv IM IP F q (InfinitesimalAction.fundamental I' G' IM M ξ q) =
      InfinitesimalAction.fundamental I G IP P (χ.groupLieAlgebraMap I' I ξ) (F q) := by
  rw [InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply]
  exact mfderiv_fundamentalVectorField_of_map_smul_monoidHom χ
    (h.isSubmersion.contMDiff.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (n := ∞) q).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (n := ∞) (F q)).mdifferentiableAt (by simp))
    (h.contMDiff_hom.mdifferentiableAt (by simp)) (fun g ↦ h.map_smul g q) ξ

variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ EM]
  [I'.Boundaryless] [IM.Boundaryless] [IsManifold IM ∞ M]

/-- The kernel of `χ` is closed, so an embedded Lie subgroup. -/
private noncomputable def embeddedLieSubgroupDataKer (h : IsOrbitSubmersion I' I IM IP χ F) :
    haveI : T2Space G' := I'.t2Space_of_lieGroup ∞
    Lie.EmbeddedLieSubgroupData I' χ.ker
      (Lie.lieSubalgebraOfSubgroup (I := I') χ.ker).toSubmodule :=
  haveI : T2Space G' := I'.t2Space_of_lieGroup ∞
  haveI : T2Space G := I.t2Space_of_lieGroup ∞
  .ofIsClosed (⟨χ, h.contMDiff_hom.continuous⟩ : G' →ₜ* G).isClosed_ker

omit [ContMDiffSMul I IP ∞ G P] in
/-- **The vertical directions of an orbit submersion** along `χ` are the values of the fundamental
vector fields of the `ξ` with `dχ ξ = 0`. -/
theorem ker_mfderiv (h : IsOrbitSubmersion I' I IM IP χ F) (q : M) :
    (mfderiv IM IP F q).ker = (LinearMap.ker (χ.groupLieAlgebraMap I' I).toLinearMap).map
      ((InfinitesimalAction.fundamental I' G' IM M).eval q) := by
  have : T2Space G' := I'.t2Space_of_lieGroup ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d := h.embeddedLieSubgroupDataKer
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := IM) (M := M)
  have := h.properSMul_ker
  have := h.isCancelSMul_ker
  let φ : ContMDiffMonoidMorphism I' I ∞ G' G := ⟨χ, h.contMDiff_hom⟩
  rw [ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion (G := χ.ker)
    𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I') χ.ker).toSubmodule) h.isSubmersion
    (fun _ _ ↦ h.apply_eq_apply_iff.trans (by simp [Subgroup.smul_def])) q,
    Subgroup.orbitTangent_fundamental_eq_map_ker_groupLieAlgebraMap (N := χ.ker) φ rfl
      h.surjective_hom
      (φ.surjective_lieMap_of_surjective_groupLieAlgebraMap h.surjective_groupLieAlgebraMap) d]

/-- **The preimage of orbit directions under an orbit submersion.** For a subspace `𝔫` of `𝔤`, a
tangent vector is sent by `dF` to a direction `η_P` with `η ∈ 𝔫` exactly when it is a direction
`ξ_M` with `dχ ξ ∈ 𝔫`. -/
theorem comap_mfderiv_map_eval [FiniteDimensional ℝ EP] [IsManifold IP ∞ P]
    (h : IsOrbitSubmersion I' I IM IP χ F) (𝔫 : Submodule ℝ (GroupLieAlgebra I G)) (q : M) :
    (𝔫.map ((InfinitesimalAction.fundamental I G IP P).eval (F q))).comap
        (mfderiv IM IP F q).toLinearMap =
      (𝔫.comap (χ.groupLieAlgebraMap I' I).toLinearMap).map
        ((InfinitesimalAction.fundamental I' G' IM M).eval q) := by
  ext v
  constructor
  · rintro ⟨η, hη, hηv⟩
    obtain ⟨ξ, rfl⟩ := h.surjective_groupLieAlgebraMap η
    -- `v` and `ξ_M(q)` have the same image, so they differ by a vertical vector.
    have hvert : v - InfinitesimalAction.fundamental I' G' IM M ξ q ∈
        (mfderiv IM IP F q).ker := by
      rw [LinearMap.mem_ker, map_sub, ← hηv, ContinuousLinearMap.coe_coe, h.mfderiv_fundamental,
        InfinitesimalAction.eval_apply, sub_self]
    rw [h.ker_mfderiv] at hvert
    obtain ⟨ζ, hζ, hζv⟩ := hvert
    refine ⟨ζ + ξ, ?_, by rw [map_add, hζv, InfinitesimalAction.eval_apply, sub_add_cancel]⟩
    have hζ' : (χ.groupLieAlgebraMap I' I).toLinearMap ζ = 0 := LinearMap.mem_ker.1 hζ
    rwa [SetLike.mem_coe, Submodule.mem_comap, map_add, hζ', zero_add]
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨χ.groupLieAlgebraMap I' I ξ, hξ, ?_⟩
    rw [InfinitesimalAction.eval_apply, InfinitesimalAction.eval_apply,
      ContinuousLinearMap.coe_coe, h.mfderiv_fundamental]

omit [ContMDiffSMul I IP ∞ G P] [FiniteDimensional ℝ E] in
/-- **Dimension count for orbit submersions**: `dim M + dim G = dim P + dim G'`. -/
theorem finrank_add_finrank [Nonempty M] (h : IsOrbitSubmersion I' I IM IP χ F) :
    finrank ℝ EM + finrank ℝ E = finrank ℝ EP + finrank ℝ E' := by
  have : T2Space G' := I'.t2Space_of_lieGroup ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d := h.embeddedLieSubgroupDataKer
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := IM) (M := M)
  have := h.properSMul_ker
  have := h.isCancelSMul_ker
  have h₁ := ProperSMul.finrank_eq_add_of_isSubmersion (G := χ.ker)
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I') χ.ker).toSubmodule)) h.isSubmersion
    (fun _ _ ↦ h.apply_eq_apply_iff.trans (by simp [Subgroup.smul_def]))
  have h₂ := Subgroup.finrank_add_finrank_of_ker_eq (N := χ.ker)
    (⟨χ, h.contMDiff_hom⟩ : ContMDiffMonoidMorphism I' I ∞ G' G) rfl h.surjective_hom
    h.surjective_groupLieAlgebraMap d
  omega

/-! ### Properness -/

omit [ContMDiffSMul I' IM ∞ G' M] [ContMDiffSMul I IP ∞ G P] [FiniteDimensional ℝ EM]
  [IM.Boundaryless] [IsManifold IM ∞ M] in
/-- **The homomorphism of an orbit submersion is a submersion**, since its differential at the
identity is surjective. -/
theorem isSubmersion_hom (h : IsOrbitSubmersion I' I IM IP χ F) : IsSubmersion I' I ∞ χ :=
  ContMDiffMonoidMorphism.isSubmersion_of_surjective_lieMap ⟨χ, h.contMDiff_hom⟩
    (ContMDiffMonoidMorphism.surjective_lieMap_of_surjective_groupLieAlgebraMap
      ⟨χ, h.contMDiff_hom⟩ h.surjective_groupLieAlgebraMap)

/-- A surjective map with continuous local sections has an everywhere-defined section which is
continuous at a given point. -/
private theorem exists_rightInverse_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Surjective f) {y : Y}
    (h : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → X, ContinuousOn s U ∧ ∀ z ∈ U, f (s z) = z) :
    ∃ s : Y → X, (∀ z, f (s z) = z) ∧ ContinuousAt s y := by
  classical
  obtain ⟨U, hU, hyU, s, hs, hfs⟩ := h
  refine ⟨U.piecewise s (surjInv hf), fun z ↦ ?_, ?_⟩
  · by_cases hz : z ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, hfs z hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, surjInv_eq hf]
  · refine (hs.continuousAt (hU.mem_nhds hyU)).congr ?_
    filter_upwards [hU.mem_nhds hyU] with z hz using (Set.piecewise_eq_of_mem _ _ _ hz).symm

variable {N : Subgroup G} {N' : Subgroup G'}

omit [ContMDiffSMul I IP ∞ G P] [FiniteDimensional ℝ EM] [IM.Boundaryless]
  [IsManifold IM ∞ M] in
/-- **Properness pulls back along an orbit submersion.** If a subgroup `N` of `G` acts properly on
`P`, its preimage `N' = χ⁻¹(N)` acts properly on `M`. Near a limit `k` of `χ g`, a smooth local
section `s` of `χ` writes `g` as the element `g s(χ g)⁻¹` of the kernel of `χ`, which acts properly,
times the convergent element `s(χ g)`. -/
theorem properSMul_comap [ProperSMul N P] (h : IsOrbitSubmersion I' I IM IP χ F)
    (hN : N.comap χ = N') : ProperSMul N' M := by
  have : ContinuousSMul G' M := ContMDiffSMul.continuousSMul (I := I') (I' := IM) ∞
  have : IsTopologicalGroup G' := topologicalGroup_of_lieGroup I' ∞
  have := h.properSMul_ker
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.2 ⟨inferInstance, fun 𝒰 q₁ q₂ hq ↦ ?_⟩
  -- The image of `𝒰` in `N × P` converges along the action, so `χ g` converges to some `k ∈ N`.
  have hmem (g : N') : χ g ∈ N := Subgroup.mem_comap.1 (hN ▸ g.property)
  have hP : Filter.Tendsto (fun p : N × P ↦ (p.1 • p.2, p.2))
      (𝒰.map fun p : N' × M ↦ ((⟨χ p.1, hmem p.1⟩ : N), F p.2)) (𝓝 (F q₁, F q₂)) := by
    rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
    refine (((h.isSubmersion.contMDiff.continuous.prodMap
      h.isSubmersion.contMDiff.continuous).tendsto _).comp hq).congr fun p ↦ ?_
    simp [Subgroup.smul_def, h.map_smul]
  obtain ⟨k, -, hk⟩ :=
    (properSMul_iff_continuousSMul_ultrafilter_tendsto.1 ‹ProperSMul N P›).2 _ _ _ hP
  rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff] at hk
  have hχ : Filter.Tendsto (fun p : N' × M ↦ χ p.1) 𝒰 (𝓝 (k : G)) :=
    (continuous_subtypeVal.tendsto _).comp hk
  obtain ⟨s, hχs, hs⟩ := exists_rightInverse_continuousAt h.surjective_hom (y := (k : G)) <| by
    obtain ⟨U, hU, hkU, s, hs, hχs⟩ :=
      h.isSubmersion_hom.exists_contMDiffOn_section_of_surjective h.surjective_hom k
    exact ⟨U, hU, hkU, s, hs.continuousOn, hχs⟩
  -- The kernel of `χ` acts properly, along the factors `g s(χ g)⁻¹`.
  have hl (g : G') : g * (s (χ g))⁻¹ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hχs, mul_inv_cancel]
  have hK : Filter.Tendsto (fun p : χ.ker × M ↦ (p.1 • p.2, p.2))
      (𝒰.map fun p : N' × M ↦ ((⟨p.1 * (s (χ p.1))⁻¹, hl p.1⟩ : χ.ker), s (χ p.1) • p.2))
      (𝓝 (q₁, s k • q₂)) := by
    rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
    refine (hq.fst_nhds.prodMk_nhds ((hs.tendsto.comp hχ).smul hq.snd_nhds)).congr fun p ↦ ?_
    simp [Subgroup.smul_def, mul_smul]
  obtain ⟨l, hlq, hl'⟩ :=
    (properSMul_iff_continuousSMul_ultrafilter_tendsto.1 ‹ProperSMul χ.ker M›).2 _ _ _ hK
  rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff] at hl'
  have hg : Filter.Tendsto (fun p : N' × M ↦ (p.1 : G')) 𝒰 (𝓝 ((l : G') * s k)) :=
    (((continuous_subtypeVal.tendsto l).comp hl').mul (hs.tendsto.comp hχ)).congr fun p ↦ by simp
  have hmem' : (l : G') * s k ∈ N' := hN ▸ Subgroup.mem_comap.2 (by
    rw [map_mul, MonoidHom.mem_ker.1 l.property, one_mul, hχs]
    exact k.property)
  refine ⟨⟨_, hmem'⟩, ?_, tendsto_subtype_rng.2 hg⟩
  rw [Subgroup.mk_smul, mul_smul]
  exact hlq

omit [LieGroup I' ∞ G'] [LieGroup I ∞ G] [ContMDiffSMul I' IM ∞ G' M] [FiniteDimensional ℝ E']
  [FiniteDimensional ℝ E] [I'.Boundaryless] [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] in
/-- **Properness descends along a surjective orbit submersion.** If the preimage `N' = χ⁻¹(N)` of a
subgroup `N` of `G` acts properly on `M` and `F` is surjective, then `N` acts properly on `P`.
Continuous local sections of `F` lift pairs `(n • x, x)` converging in `P` to pairs `(g • q, q)`
converging in `M`, with `χ g = n`. -/
theorem properSMul_of_surjective [ProperSMul N' M] (h : IsOrbitSubmersion I' I IM IP χ F)
    (hN : N.comap χ = N') (hF : Surjective F) : ProperSMul N P := by
  have : ContinuousSMul G P := ContMDiffSMul.continuousSMul (I := I) (I' := IP) ∞
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.2 ⟨inferInstance, fun 𝒰 x₁ x₂ hx ↦ ?_⟩
  have hsec (x : P) : ∃ σ : P → M, (∀ y, F (σ y) = y) ∧ ContinuousAt σ x :=
    exists_rightInverse_continuousAt hF <| by
      obtain ⟨U, hU, hxU, σ, hσ, hFσ⟩ :=
        h.isSubmersion.exists_contMDiffOn_section_of_surjective hF x
      exact ⟨U, hU, hxU, σ, hσ.continuousOn, hFσ⟩
  obtain ⟨σ₁, hFσ₁, hσ₁⟩ := hsec x₁
  obtain ⟨σ₂, hFσ₂, hσ₂⟩ := hsec x₂
  -- Lift each `n` to an element `g` with `χ g = n` and `g • σ₂ x = σ₁ (n • x)`.
  have hlift (p : N × P) : ∃ g : G', χ g = p.1 ∧ g • σ₂ p.2 = σ₁ (p.1 • p.2) := by
    obtain ⟨g, hg⟩ := h.surjective_hom p.1
    obtain ⟨l, hl, hlg⟩ := h.exists_smul_eq (q := g • σ₂ p.2) (q' := σ₁ (p.1 • p.2)) <| by
      rw [h.map_smul, hg, hFσ₂, hFσ₁, Subgroup.smul_def]
    exact ⟨l * g, by rw [map_mul, MonoidHom.mem_ker.1 hl, one_mul, hg], by rw [mul_smul, hlg]⟩
  choose g hgχ hg using hlift
  have hmem (p : N × P) : g p ∈ N' := hN ▸ Subgroup.mem_comap.2 (by rw [hgχ]; exact p.1.property)
  have hM : Filter.Tendsto (fun p : N' × M ↦ (p.1 • p.2, p.2))
      (𝒰.map fun p ↦ ((⟨g p, hmem p⟩ : N'), σ₂ p.2)) (𝓝 (σ₁ x₁, σ₂ x₂)) := by
    rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff]
    refine ((hσ₁.tendsto.comp hx.fst_nhds).prodMk_nhds (hσ₂.tendsto.comp hx.snd_nhds)).congr
      fun p ↦ ?_
    simp [Subgroup.smul_def, hg]
  obtain ⟨g₀, hg₀, hg₀'⟩ :=
    (properSMul_iff_continuousSMul_ultrafilter_tendsto.1 ‹ProperSMul N' M›).2 _ _ _ hM
  rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff] at hg₀'
  have hn : Filter.Tendsto (fun p : N × P ↦ (p.1 : G)) 𝒰 (𝓝 (χ g₀)) :=
    (((h.contMDiff_hom.continuous.tendsto _).comp
      ((continuous_subtypeVal.tendsto _).comp hg₀')).congr fun p ↦ hgχ p)
  refine ⟨⟨χ g₀, Subgroup.mem_comap.1 (hN ▸ g₀.property)⟩, ?_, tendsto_subtype_rng.2 hn⟩
  rw [Subgroup.mk_smul, ← hFσ₂ x₂, ← h.map_smul, ← Subgroup.smul_def, hg₀, hFσ₁]

end IsOrbitSubmersion

end TauCeti
