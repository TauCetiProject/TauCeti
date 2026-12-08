/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit
public import TauCeti.Geometry.Manifold.Groupoid.Functor
public import TauCeti.Geometry.Symplectic.Groupoid.Hamiltonian

/-!
# The restriction of the cotangent groupoid to a coadjoint orbit

Let `G` be a real Lie group with Lie algebra `𝔤`, and let `T*G ⇉ 𝔤*` be its cotangent groupoid,
the action groupoid `G ⋉ 𝔤*` of the coadjoint action
(`TauCeti.CotangentGroupoid.arrowDiffeomorph`). Fix `ν ∈ 𝔤*` and let `O = G ⧸ G_ν` be its
coadjoint orbit, with its homogeneous smooth structure, on which `G` acts by left multiplication.
Its points are cosets, not covectors, and the orbit map `ι_O([g]) = Ad*_g ν` need not be an
embedding. This file identifies the action groupoid `G ⋉ O` with the restriction `(T*G)|_O` of the
cotangent groupoid to the orbit, in intrinsic coordinates: `(T*G)|_O = G × O`, with source
`s(g, o) = o` and target `t(g, o) = g · o`.

The orbit map is an injective equivariant map into the coadjoint module
(`TauCeti.CotangentGroupoid.orbitHom`, `TauCeti.CotangentGroupoid.orbitHom_injective`), and it is
smooth (`TauCeti.CotangentGroupoid.contMDiff_orbitHom`): composed with the projection
`G → O`, it is the smooth map `g ↦ Ad*_g ν`, and the projection is a submersion. It induces the
functor `ι_O : G ⋉ O ⥤ T*G` (`TauCeti.CotangentGroupoid.orbitFunctor`), which keeps the label of
every arrow and moves its source by `ι_O`.

* The functor is fully faithful (`TauCeti.CotangentGroupoid.instFullOrbitFunctor`,
  `TauCeti.CotangentGroupoid.instFaithfulOrbitFunctor`) and injective on objects
  (`TauCeti.CotangentGroupoid.orbitFunctor_obj_injective`), so it identifies `G ⋉ O` with the
  full subgroupoid of `T*G` on the covectors of the orbit of `ν`
  (`TauCeti.CotangentGroupoid.range_orbitFunctor_obj`). Its arrows are exactly the arrows of
  `T*G` whose source lies in the orbit (`TauCeti.CotangentGroupoid.range_mapTotal_orbitFunctor`);
  the target `Ad*_g a` of such an arrow is then in the orbit too. This is the invariant
  restriction `s⁻¹(O) ∩ t⁻¹(O)`.
* The functor is smooth, on objects and on arrows, for the product atlases of label and source
  (`TauCeti.CotangentGroupoid.isContMDiff_orbitFunctor`), and its arrow map is injective
  (`TauCeti.CotangentGroupoid.mapTotal_orbitFunctor_injective`).
* The isotropy group of `G ⋉ O` at `o` is the stabilizer `G_o` of `o`
  (`CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`). Since `ι_O` is injective and
  equivariant, `G_o` is the coadjoint stabilizer of the covector `ι_O(o)`
  (`TauCeti.MulAction.stabilizer_eq_of_injective`), the isotropy group of `T*G` there; at the coset
  of `g` it is the stabilizer of `Ad*_g ν`, the conjugate `g G_ν g⁻¹`.
* `G` acts transitively on `O`, so `G ⋉ O` is connected (Mathlib's instance
  `CategoryTheory.ActionCategory.instIsConnectedOfIsPretransitiveOfNonempty`): the coadjoint orbit
  is a single orbit of its action groupoid.

No embedding of `O` in `𝔤*` and no symplectic structure on the restricted groupoid is used. The
orbit model `W_O`, its identification with `G ×_{G_ν} μ⁻¹(ν)` and the comparison of reduced forms
belong to the reduction theory that consumes this description.

## Main definitions

* `TauCeti.CotangentGroupoid.orbitHom`: the orbit map `[g] ↦ Ad*_g ν` as an equivariant map to
  the coadjoint module.
* `TauCeti.CotangentGroupoid.orbitFunctor`: the induced functor `G ⋉ O ⥤ T*G`.

## Main results

* `TauCeti.CotangentGroupoid.instFullOrbitFunctor`,
  `TauCeti.CotangentGroupoid.instFaithfulOrbitFunctor`,
  `TauCeti.CotangentGroupoid.orbitFunctor_obj_injective`: the functor is fully faithful and
  injective on objects.
* `TauCeti.CotangentGroupoid.range_orbitFunctor_obj`,
  `TauCeti.CotangentGroupoid.range_mapTotal_orbitFunctor`: its objects are the covectors of the
  orbit, and its arrows the arrows with source in the orbit.
* `TauCeti.CotangentGroupoid.isContMDiff_orbitFunctor`: it is a smooth functor.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40 (the cotangent groupoid and
  its restriction to a coadjoint orbit).
* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function MulAction TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti.CotangentGroupoid

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (ν : Module.Dual ℝ (GroupLieAlgebra I G))

/-! ### The orbit map -/

/-- The orbit map `[g] ↦ Ad*_g ν` of the coadjoint orbit `G ⧸ G_ν`, read in the coadjoint module
on which the cotangent groupoid `T*G ⇉ 𝔤*` has its objects, as a `G`-equivariant map. -/
def orbitHom : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν →[G] CoadjointModule I G :=
  momentHom ((coadjointRepresentation ℝ I G).orbitMap ν)
    ((coadjointRepresentation ℝ I G).orbitMap_smul ν)

/-- The orbit map sends the coset of `g` to the covector `Ad*_g ν`. -/
@[simp]
theorem orbitHom_mk (g : G) :
    orbitHom ν (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) =
      CoadjointModule.of
        (LinearMap.toContinuousLinearMap (coadjointRepresentation ℝ I G g ν) : E →L[ℝ] ℝ) := by
  rw [orbitHom, momentHom_apply, Representation.orbitMap_mk]

/-- The orbit map sends the base point, the coset of `1`, to `ν`. -/
theorem orbitHom_mk_one :
    orbitHom ν ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) =
      (objOf I G ν).back := by
  rw [orbitHom_mk, map_one, one_apply_eq_self]
  rfl

/-- The orbit map is injective. -/
theorem orbitHom_injective : Function.Injective (orbitHom ν) := by
  intro x y hxy
  rw [orbitHom, momentHom_apply, momentHom_apply] at hxy
  refine (coadjointRepresentation ℝ I G).orbitMap_injective ν (LinearMap.ext fun X ↦ ?_)
  exact DFunLike.congr_fun (CoadjointModule.of.injective hxy) X

/-- The image of the orbit map is the orbit of `ν` in the coadjoint module. -/
theorem range_orbitHom :
    Set.range (orbitHom ν) = orbit G ((objOf I G ν).back) := by
  rw [← orbitHom_mk_one]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | H g =>
      refine ⟨g, ?_⟩
      change g • orbitHom ν ((1 : G) : G ⧸ _) = orbitHom ν (g : G ⧸ _)
      rw [← map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  · rintro ⟨g, rfl⟩
    exact ⟨_, map_smul _ g _⟩

/-- **The orbit map is smooth.** Composed with the projection `G → G ⧸ G_ν`, a submersion, it is
the smooth map `g ↦ Ad*_g ν` into the coadjoint module. -/
theorem contMDiff_orbitHom [I.Boundaryless] :
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      𝓘(ℝ, CoadjointModule I G) ∞ (orbitHom ν) := by
  refine ((Module.Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    ν).contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 ?_
  have h : orbitHom ν ∘ (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) =
      fun g ↦ g • orbitHom ν ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) := by
    funext g
    change orbitHom ν (g : G ⧸ _) = g • orbitHom ν ((1 : G) : G ⧸ _)
    rw [← map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  rw [h]
  exact contMDiff_id.smul contMDiff_const

/-! ### The orbit functor -/

/-- The functor `G ⋉ O ⥤ T*G` from the action groupoid of the coadjoint orbit `O = G ⧸ G_ν` to the
cotangent groupoid, induced by the orbit map: it sends the coset of `g` to the covector
`Ad*_g ν` and keeps the label of every arrow. -/
def orbitFunctor :
    ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) ⥤
      ActionCategory G (CoadjointModule I G) :=
  ActionCategory.map (MonoidHom.id G) (orbitHom ν)

/-- The orbit functor sends a point of the orbit to its covector. -/
@[simp]
theorem back_orbitFunctor_obj
    (a : ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :
    ((orbitFunctor ν).obj a).back = orbitHom ν a.back :=
  ActionCategory.back_map_obj _ _ a

/-- The orbit functor keeps the label of every arrow. -/
@[simp]
theorem orbitFunctor_map_hom
    {a b : ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)} (f : a ⟶ b) :
    ((orbitFunctor ν).map f).hom = f.hom :=
  ActionCategory.map_map_hom _ _ f

/-- The orbit functor is faithful: it keeps labels. -/
instance instFaithfulOrbitFunctor : (orbitFunctor ν).Faithful :=
  ActionCategory.faithful_map _ _ injective_id

/-- The orbit functor is full: an arrow of `T*G` between two covectors of the orbit comes from an
arrow of `G ⋉ O`, because the orbit map is injective. -/
instance instFullOrbitFunctor : (orbitFunctor ν).Full :=
  ActionCategory.full_map_of_injective _ (orbitHom_injective ν)

/-- The orbit functor is injective on objects. -/
theorem orbitFunctor_obj_injective : Function.Injective (orbitFunctor ν).obj := by
  intro a b hab
  have h : a.back = b.back := orbitHom_injective ν (by
    simpa only [back_orbitFunctor_obj] using congrArg ActionCategory.back hab)
  rw [← ActionCategory.back_coe a, ← ActionCategory.back_coe b, h]

/-- **The objects of the restriction.** The objects of `T*G` in the image of the orbit functor are
the covectors of the orbit of `ν`. -/
theorem range_orbitFunctor_obj :
    Set.range (orbitFunctor ν).obj = {c | c.back ∈ orbit G ((objOf I G ν).back)} := by
  ext c
  rw [Set.mem_ofPred_eq, ← range_orbitHom]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.back, (back_orbitFunctor_obj ν a).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨(x : ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)), ?_⟩
    rw [← ActionCategory.back_coe c, ← ActionCategory.back_coe ((orbitFunctor ν).obj _),
      back_orbitFunctor_obj, ActionCategory.coe_back, hx]

/-- **The arrows of the restriction.** The arrows of `T*G` in the image of the orbit functor are
exactly the arrows whose source lies in the orbit of `ν`; their target `Ad*_g a` then lies in
the orbit as well. In label-source coordinates this is `(T*G)|_O = G × O`. -/
theorem range_mapTotal_orbitFunctor :
    Set.range (orbitFunctor ν).toPrefunctor.mapTotal =
      {f | f.left.back ∈ orbit G ((objOf I G ν).back)} := by
  ext f
  rw [Set.mem_ofPred_eq, ← range_orbitHom]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.left.back, by rw [Prefunctor.mapTotal_left, Functor.toPrefunctor_obj,
      back_orbitFunctor_obj]⟩
  · rintro ⟨x, hx⟩
    refine ⟨(ActionCategory.totalEquiv G _).symm (f.hom.hom, x), ?_⟩
    apply (ActionCategory.totalEquiv G (CoadjointModule I G)).injective
    rw [orbitFunctor, ActionCategory.mapTotal_totalEquiv_symm, Equiv.apply_symm_apply,
      ActionCategory.totalEquiv_apply, MonoidHom.id_apply, hx]

/-- The orbit functor is injective on arrows. -/
theorem mapTotal_orbitFunctor_injective :
    Function.Injective (orbitFunctor ν).toPrefunctor.mapTotal := by
  intro f f' h
  apply (ActionCategory.totalEquiv G _).injective
  have h' := congrArg (ActionCategory.totalEquiv G (CoadjointModule I G)) h
  rw [← (ActionCategory.totalEquiv G _).symm_apply_apply f,
    ← (ActionCategory.totalEquiv G _).symm_apply_apply f', orbitFunctor,
    ActionCategory.mapTotal_totalEquiv_symm, ActionCategory.mapTotal_totalEquiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact Prod.ext (by simpa only [MonoidHom.id_apply] using congrArg Prod.fst h')
    (orbitHom_injective ν (congrArg Prod.snd h'))

/-- **The orbit functor is smooth**, on objects and on arrows with the product atlases of label
and source. -/
theorem isContMDiff_orbitFunctor [I.Boundaryless] :
    (orbitFunctor ν).IsContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)))
      (I.prod 𝓘(ℝ, CoadjointModule I G)) ∞ := by
  refine ⟨by
    unfold orbitFunctor
    exact ActionGroupoid.contMDiff_map_obj _ _ _ _ (contMDiff_orbitHom ν), ?_⟩
  rw [← (ActionGroupoid.arrowDiffeomorph I 𝓘(ℝ, CoadjointModule I G) ∞ G
    (CoadjointModule I G)).contMDiff_diffeomorph_comp_iff le_rfl]
  have h : ActionGroupoid.arrowDiffeomorph I 𝓘(ℝ, CoadjointModule I G) ∞ G (CoadjointModule I G) ∘
      (orbitFunctor ν).toPrefunctor.mapTotal = Prod.map id (orbitHom ν) ∘
        ActionGroupoid.arrowDiffeomorph I
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞ G
          (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) := by
    funext f
    simp only [comp_apply, ActionGroupoid.arrowDiffeomorph_apply, Prod.map_apply, id_eq,
      Prefunctor.mapTotal_hom, Prefunctor.mapTotal_left, Functor.toPrefunctor_map,
      Functor.toPrefunctor_obj, orbitFunctor_map_hom, back_orbitFunctor_obj]
  rw [h]
  exact (contMDiff_id.prodMap (contMDiff_orbitHom ν)).comp
    (ActionGroupoid.arrowDiffeomorph _ _ _ _ _).contMDiff

end TauCeti.CotangentGroupoid
