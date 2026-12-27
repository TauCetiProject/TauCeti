/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Groupoid.Orbit.FiberProduct
public import TauCeti.Geometry.Symplectic.Groupoid.Reduction
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Quotient

/-!
# Groupoid reduction and orbit reduction

Let a Lie group `G` act smoothly and properly by symplectomorphisms on a symplectic manifold
`(M, σ)`, with coadjoint-equivariant moment map `μ : M → 𝔤*`, let `c` be a regular value of `μ`,
and let the coadjoint stabilizer `G_c` act freely on the level `μ⁻¹(c)`. Let `O = G ⧸ G_c` be the
coadjoint orbit of `c`, with orbit map `ι_O [g] = Ad*_g c`. There are three reduced spaces:

* the reduced space `Z_c / Γ_c` of the action of the cotangent groupoid `T*G ⇉ 𝔤*` at `c`, the
  orbit space of its isotropy group `Γ_c` acting on the fibre `Z_c` of the anchor over `c`
  (`TauCeti.GroupoidAction.IsotropyQuotient`), with the reduced form
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm` descended from the restriction of `σ`
  to the fibre;
* the Marsden–Weinstein–Meyer reduced space `μ⁻¹(c) / G_c`, with the form `ω_red` descended from
  the restriction of `σ` to the level;
* the orbit-reduced space `W_O ⧸ G`, the quotient by the diagonal action of `G` of the orbit fibre
  product `W_O = {(x, o) ∈ M × O | μ(x) = ι_O(o)}` (`TauCeti.OrbitFiberProduct`), which
  parametrizes `μ⁻¹(O)`, with the form `η` such that `π_W^* η = pr_M^* σ - pr_O^* ω_KKS`.

The groupoid reduced space is diffeomorphic to the other two, and the diffeomorphisms match the
reduced forms. Through the diffeomorphism `Φ : Z_c / Γ_c ≃ μ⁻¹(c) / G_c`, `[x] ↦ [x]`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient`), the
groupoid reduced form is the Marsden–Weinstein–Meyer form
(`mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
This file composes `Φ` with the inverse of the diffeomorphism `e : W_O ⧸ G ≃ μ⁻¹(c) / G_c`,
`e [(x, g G_c)] = [g⁻¹ • x]`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientDiffeomorph`), to obtain

`Ψ : Z_c / Γ_c ≃ W_O ⧸ G`, `Ψ [x] = [(x, G_c)]`

(`isotropyQuotientDiffeomorphOrbitFiberProductQuotient`), and proves that it matches the reduced
forms: a two-form `η` on `W_O ⧸ G` satisfies `π_W^* η = pr_M^* σ - pr_O^* ω_KKS` exactly when
`Ψ^* η` is the groupoid reduced form
(`mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff`). All
declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.
So reduction by the isotropy of the cotangent groupoid at the point `c` of the orbit recovers the
reduction of `μ⁻¹(O)` by all of `G`, `μ⁻¹(O) / G ≅ μ⁻¹(c) / G_c`, with diffeomorphisms that match
the reduced forms.

As a map, `Ψ` is induced by the restriction `G ⋉ O ⥤ T*G` of the cotangent groupoid to the orbit
(`TauCeti.CotangentGroupoid.orbitFunctor`): it is inverse to the bijection
`W_O / G ≃ Z_c / Γ_c` that identifies `W_O / G` with the isotropy quotient at `G_c` of the action
of `G ⋉ O` on `W_O` along `(x, o) ↦ o`, and that isotropy quotient with the isotropy quotient of
the action of `T*G` on `M` at `c`
(`coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient`, with the bijection
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`).

## Main definitions

* `isotropyQuotientDiffeomorphOrbitFiberProductQuotient`: the diffeomorphism
  `Z_c / Γ_c ≃ W_O ⧸ G`.

## Main results

* `isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk`,
  `isotropyQuotientDiffeomorphOrbitFiberProductQuotient_symm_mk`: the formulas
  `Ψ [x] = [(x, G_c)]` and `Ψ⁻¹ [(x, g G_c)] = [g⁻¹ • x]`.
* `mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff`: `Ψ`
  matches the orbit-reduced forms with the groupoid reduced form.
* `coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient`: `Ψ` is the map of orbit spaces
  induced by the action of `G ⋉ O = (T*G)|_O` on `W_O`.

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
* J.-P. Ortega, T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction and its equivalence with point reduction).
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {κ : Type*} [Fintype κ]
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  (b : Basis κ ℝ (GroupLieAlgebra I G))

/-- **The groupoid reduced space is the orbit-reduced space.** With the hypotheses of the
Marsden–Weinstein–Meyer theorem, the reduced space `Z_c / Γ_c` of the cotangent groupoid action at
`c` is diffeomorphic to the quotient `W_O ⧸ G` of the orbit fibre product
`W_O = {(x, o) ∈ M × O | μ(x) = ι_O(o)}`, which parametrizes `μ⁻¹(O)` for the coadjoint orbit `O`
of `c`, by `[x] ↦ [(x, G_c)]` (`isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk`, in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
It is the composite of the diffeomorphisms of both spaces with the Marsden–Weinstein–Meyer reduced
space `μ⁻¹(c) / G_c`, which is built here with the closed-subgroup Lie group structure on `G_c`
(`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`). -/
def isotropyQuotientDiffeomorphOrbitFiberProductQuotient :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c) ≃ₘ⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
            finrank ℝ (CoadjointModule I G)) → ℝ) -
              IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
                (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
          (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace E (Fin (finrank ℝ E' + finrank ℝ
        (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ))⟯
      MulAction.orbitRel.Quotient G (OrbitFiberProduct μ c b) :=
  haveI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := h.isotropyQuotientChartedSpace hreg
  letI := h.orbitRelQuotientChartedSpace c hreg rfl
    (EmbeddedLieSubgroupData.ofIsClosed (isClosed_stabilizer_coadjointRepresentation I c))
  letI := h.orbitFiberProductMulAction c b
  letI := h.orbitFiberProductQuotientChartedSpace c hreg b
  (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg rfl
      (EmbeddedLieSubgroupData.ofIsClosed (isClosed_stabilizer_coadjointRepresentation I c))).trans
    (h.orbitFiberProductQuotientDiffeomorph hreg b rfl
      (EmbeddedLieSubgroupData.ofIsClosed (isClosed_stabilizer_coadjointRepresentation I c))).symm

/-- **The formula for the diffeomorphism `Z_c / Γ_c ≃ W_O ⧸ G`**: it sends the orbit of a point
`x` of the fibre under the isotropy group to the orbit of `(x, G_c)` under `G`. -/
@[simp]
theorem isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c}) :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b (Quotient.mk'' x) =
      Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b))
        ⟨((x : M), ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)),
          (h.components_eq_orbitMap_iff b).2 (by
            simpa using (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 x.property)⟩ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d :=
    EmbeddedLieSubgroupData.ofIsClosed (I := I) (isClosed_stabilizer_coadjointRepresentation I c)
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg rfl d
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  rw [isotropyQuotientDiffeomorphOrbitFiberProductQuotient, Diffeomorph.coe_trans,
    Function.comp_apply, isotropyQuotientDiffeomorphOrbitRelQuotient_mk,
    orbitFiberProductQuotientDiffeomorph_symm_mk]

/-- **The formula for the inverse diffeomorphism `W_O ⧸ G ≃ Z_c / Γ_c`**: it sends the orbit of
`(x, g G_c)` under `G` to the orbit of `g⁻¹ • x`, a point of the fibre over `c`, under the
isotropy group. -/
theorem isotropyQuotientDiffeomorphOrbitFiberProductQuotient_symm_mk (x : M) (g : G)
    (hp : ((x, (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)) :
      M × G ⧸ (coadjointRepresentation ℝ I G).stabilizer c) ∈
        {p | (fun i ↦ μ p.1 (b i)) =
          fun i ↦ (coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)}) :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    (h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b).symm
        (Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b)) ⟨(x, g), hp⟩) =
      Quotient.mk'' ⟨g⁻¹ • x, (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
        (h.mem_levelSubMulAction.1 (h.inv_smul_mem_levelSubMulAction b ⟨(x, g), hp⟩ rfl))⟩ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d :=
    EmbeddedLieSubgroupData.ofIsClosed (I := I) (isClosed_stabilizer_coadjointRepresentation I c)
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg rfl d
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  rw [isotropyQuotientDiffeomorphOrbitFiberProductQuotient, Diffeomorph.symm_trans',
    Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.symm_symm,
    orbitFiberProductQuotientDiffeomorph_mk, isotropyQuotientDiffeomorphOrbitRelQuotient_symm_mk]

/-- **The groupoid reduction diffeomorphism comes from the restricted groupoid.** As a map, the
diffeomorphism `Ψ : Z_c / Γ_c ≃ W_O ⧸ G`, `[x] ↦ [(x, G_c)]`, is the inverse of the bijection
`W_O / G ≃ Z_c / Γ_c` at the base point `G_c` of the orbit
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`),
the composite of the identification of `W_O / G` with the isotropy quotient at `G_c` of the action
of `G ⋉ O` on `W_O` and of the identification of that isotropy quotient with the isotropy
quotient of the cotangent groupoid action at `c`, through the restriction `G ⋉ O ⥤ T*G`. -/
theorem coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    ⇑(h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b) =
      ⇑(h.orbitFiberProductQuotientEquivIsotropyQuotient b
        ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
        (by rw [Representation.orbitMap_mk, map_one, one_apply_eq_self])).symm := by
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  funext q
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk, Equiv.eq_symm_apply]
  exact h.orbitFiberProductQuotientEquivIsotropyQuotient_mk b _ _ x

/-- **The groupoid reduced form is the orbit-reduced form.** Let `G` act properly, by maps
preserving `σ`, with equivariant moment map `μ`, let `c` be a regular value of `μ`, and let `G_c`
act freely on the level `μ⁻¹(c)`. A two-form `η` on the quotient `W_O ⧸ G` of the orbit fibre
product satisfies

`π_W^* η = pr_M^* σ - pr_O^* ω_KKS`

on `W_O`, for the quotient map `π_W`, the projections `pr_M (x, o) = x` and `pr_O (x, o) = o` and
the Kirillov–Kostant–Souriau form `ω_KKS` on `O`, exactly when the diffeomorphism
`Ψ : Z_c / Γ_c ≃ W_O ⧸ G` (`isotropyQuotientDiffeomorphOrbitFiberProductQuotient`, in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) pulls it back to the reduced form of
the cotangent groupoid action (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`). So
`Ψ` pulls the orbit-reduced form back to the groupoid reduced form. -/
theorem mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (η : letI := h.orbitFiberProductMulAction c b
      letI := h.orbitFiberProductQuotientChartedSpace c hreg b
      haveI := h.isManifold_orbitFiberProductQuotient hreg b
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E (Fin (finrank ℝ E' + finrank ℝ
          (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer c)) -
            finrank ℝ (κ → ℝ)) → ℝ))
        (MulAction.orbitRel.Quotient G (OrbitFiberProduct μ c b))) :
    letI := h.isotropyQuotientChartedSpace hreg
    haveI := h.isManifold_isotropyQuotient hreg
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProductQuotient hreg b
    haveI := h.isLieGroupoidAction
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    SmoothForm.mpullback _
        (h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b).contMDiff η =
        (h.isMultiplicativeAction hG).reducedForm (h.isRegularValue_anchor hreg) ↔
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b)))
          (h.isSubmersion_quotientMk_orbitFiberProduct hreg b).contMDiff η =
        SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.1)
            (contMDiff_fst.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff) σ -
          SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.2)
            (contMDiff_snd.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
            c.coadjointOrbitForm := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d :=
    EmbeddedLieSubgroupData.ofIsClosed (I := I) (isClosed_stabilizer_coadjointRepresentation I c)
  let := h.isotropyQuotientChartedSpace hreg
  have := h.isManifold_isotropyQuotient hreg
  let := h.orbitRelQuotientChartedSpace c hreg rfl d
  have := h.isManifold_orbitRelQuotient hreg rfl d
  let := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  have := h.isManifold_orbitFiberProductQuotient hreg b
  set e := h.orbitFiberProductQuotientDiffeomorph hreg b rfl d
  -- `Ψ = e⁻¹ ∘ Φ`, so `Ψ^* η = Φ^* (e⁻¹)^* η`, and `(e⁻¹)^* η` is compared with the
  -- Marsden–Weinstein–Meyer form on `μ⁻¹(c) / G_c`, read on `W_O` through `q_W = e ∘ π_W`.
  have he : ⇑e ∘ Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b)) =
      h.orbitFiberProductProj c b :=
    funext (h.orbitFiberProductQuotientDiffeomorph_quotientMk hreg b rfl d)
  have hΨ : SmoothForm.mpullback _
      (h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b).contMDiff η =
      SmoothForm.mpullback _ (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg rfl d).contMDiff
        (SmoothForm.mpullback _ e.symm.contMDiff η) :=
    SmoothForm.mpullback_trans (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg rfl d) e.symm η
  have hπ := (h.isSubmersion_quotientMk_orbitFiberProduct hreg b).contMDiff
  have hq : SmoothForm.mpullback (h.orbitFiberProductProj c b)
      (h.isSubmersion_orbitFiberProductProj hreg rfl d b).contMDiff
      (SmoothForm.mpullback _ e.symm.contMDiff η) =
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b))) hπ η := by
    rw [SmoothForm.mpullback_congr _ (e.contMDiff.comp hπ) he.symm,
      ← SmoothForm.mpullback_mpullback _ _ hπ e.contMDiff, SmoothForm.mpullback_mpullback_symm]
  rw [hΨ, h.mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff hreg rfl d hG,
    h.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub hreg rfl d b hG, hq]

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
