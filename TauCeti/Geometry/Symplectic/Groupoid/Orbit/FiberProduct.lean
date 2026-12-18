/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Action
public import TauCeti.Geometry.Symplectic.Groupoid.CoadjointOrbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Quotient

/-!
# The action of the restricted cotangent groupoid on the preimage of a coadjoint orbit

Let a Lie group `G` act on a manifold `M` with a coadjoint-equivariant moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), so that the cotangent groupoid `T*G ⇉ 𝔤*`, the
action groupoid `G ⋉ 𝔤*` of the coadjoint action, acts on `M` along `μ`: the arrow `(g, μ(x))`
sends `x` to `g • x` (`TauCeti.GroupoidAction.instActionCategory` applied to
`TauCeti.CotangentGroupoid.momentHom`). Let `O = G ⧸ G_c` be the coadjoint orbit of `c ∈ 𝔤*`, with
orbit map `ι_O [g] = Ad*_g c`, and let

`W_O = {(x, o) ∈ M × O | μ(x) = ι_O(o)}`

be the orbit fibre product (`TauCeti.OrbitFiberProduct`), which parametrizes the preimage
`μ⁻¹(O)`. The diagonal action of `G` preserves `W_O`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductMulAction`), and the projection
`pr_O : W_O → O`, `(x, o) ↦ o`, is equivariant
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductSnd`). So the action groupoid
`G ⋉ O`, which is the restriction `(T*G)|_O` of the cotangent groupoid to the orbit
(`TauCeti.CotangentGroupoid.orbitFunctor`), acts on `W_O` along `pr_O`: the arrow `(g, o)` sends
`(x, o)` to `(g • x, g • o)`. This file compares this action with the action of `T*G` on `M`.

* **It is the restriction of the cotangent groupoid action.** The orbit functor
  `ι_O : G ⋉ O ⥤ T*G` sends an arrow with source `o` to an arrow with source `ι_O(o) = μ(x)`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.left_mapTotal_orbitFunctor`), and the first
  component of `a · (x, o)` is `ι_O(a) · x`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.fst_act_orbitFiberProduct`).
* **Its isotropy quotients are those of the cotangent groupoid.** At a point `o` of the orbit, with
  `c' = ι_O(o)`, the fibre of `pr_O` over `o` is the level `μ⁻¹(c')` and the isotropy group of
  `G ⋉ O` at `o` is the coadjoint stabilizer `G_(c')`, so the orbit space of the isotropy action
  on the fibre is the reduced space `Z_(c') / Γ_(c')` of the cotangent groupoid action at `c'`, by
  `[(x, o)] ↦ [x]`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv`).
  Injectivity uses that `ι_O` is injective: an element of `G` carrying `x` to `x'` in `μ⁻¹(c')`
  fixes `c'`, hence fixes `o`.
* **The orbit space is every isotropy quotient.** Since `G` acts transitively on `O`, the orbit
  space of the isotropy action at any `o` is the orbit space `W_O / G`
  (`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`), compatibly with the
  bijections between the isotropy quotients at different points induced by the arrows of
  `G ⋉ O` (`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient_isotropyQuotientEquiv`).
  Composing, `μ⁻¹(O) / G` is in bijection with `μ⁻¹(c') / G_(c')` for every point `c'` of the
  orbit, by `[(x, o)] ↦ [x]` for `x ∈ μ⁻¹(c')`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`).

At the base point `o = G_c` the last bijection is inverse to the diffeomorphism
`Z_c / Γ_c ≃ W_O ⧸ G` of groupoid reduction
(`coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), which is therefore the map of orbit spaces
induced by the restriction `G ⋉ O ⥤ T*G`. Nothing in this file uses a smooth structure: the
statements hold for any coadjoint-equivariant moment map, without regularity of `c` or properness
of the action.

## Main definitions

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `orbitFiberProductSnd`: the projection `W_O → O` as a `G`-equivariant map, the anchor of the
  action of `G ⋉ O`.
* `orbitFiberProductIsotropyQuotientEquiv`: the isotropy quotient of `G ⋉ O` acting on `W_O` at
  `o` is the isotropy quotient of `T*G` acting on `M` at `ι_O(o)`.
* `orbitFiberProductQuotientEquivIsotropyQuotient`: `W_O / G ≃ μ⁻¹(c') / G_(c')` for every point
  `c'` of the orbit.

## Main results

* `left_mapTotal_orbitFunctor`, `fst_act_orbitFiberProduct`: the action of `G ⋉ O` on `W_O` is
  carried by the orbit functor to the action of `T*G` on `M`.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40 (the cotangent groupoid,
  its restriction to a coadjoint orbit and Hamiltonian actions as its actions).
* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {κ : Type*}

namespace SmoothTwoForm.IsEquivariantMomentMap

variable (h : σ.IsEquivariantMomentMap μ) (b : Basis κ ℝ (GroupLieAlgebra I G))

/-! ### The action of `G ⋉ O` on `W_O` -/

variable (c) in
/-- **The projection of the orbit fibre product to the coadjoint orbit**, `(x, o) ↦ o`, as a
`G`-equivariant map for the diagonal action on `W_O`. It is the anchor along which the action
groupoid `G ⋉ O` acts on `W_O` (`TauCeti.GroupoidAction.instActionCategory`). -/
def orbitFiberProductSnd :
    letI := h.orbitFiberProductMulAction c b
    OrbitFiberProduct μ c b →[G] G ⧸ (coadjointRepresentation ℝ I G).stabilizer c :=
  letI := h.orbitFiberProductMulAction c b
  { toFun := fun p ↦ p.val.2
    map_smul' := fun k p ↦ congrArg Prod.snd (h.coe_smul_orbitFiberProduct b k p) }

@[simp]
theorem orbitFiberProductSnd_apply (p : OrbitFiberProduct μ c b) :
    h.orbitFiberProductSnd c b p = p.val.2 :=
  (rfl)

/-- A point of the fibre of `pr_O` over `o` has second component `o`. -/
private theorem snd_eq_of_objEquiv_eq {o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c}
    (p : OrbitFiberProduct μ c b)
    (hp : ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p) =
      ActionCategory.objEquiv G _ o) :
    p.val.2 = o :=
  (h.orbitFiberProductSnd_apply b p).symm.trans ((ActionCategory.objEquiv G _).injective hp)

/-- A point `(x, o)` of `W_O` over `o` lies in the fibre of the anchor of `T*G` over any `c'`
with `ι_O(o) = c'`, since `μ(x) = ι_O(o)`. -/
theorem anchor_fst_eq_objOf (p : OrbitFiberProduct μ c b)
    {o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c}
    (hp : ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p) =
      ActionCategory.objEquiv G _ o)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') :
    ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul p.val.1) = CotangentGroupoid.objOf I G c' :=
  (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
    (((components_eq_orbitMap_iff_apply_eq b).1 p.property).trans
      ((congrArg _ (h.snd_eq_of_objEquiv_eq b p hp)).trans hc))

/-- Conversely, a point `x` of the level `μ⁻¹(c')`, the fibre of the anchor of `T*G` over `c'`,
gives the point `(x, o)` of `W_O` for every `o` with `ι_O(o) = c'`. -/
theorem components_eq_orbitMap_of_anchor_eq_objOf
    {o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c}
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') {x : M}
    (hx : ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c') :
    (fun i ↦ μ x (b i)) = fun i ↦ (coadjointRepresentation ℝ I G).orbitMap c o (b i) :=
  (components_eq_orbitMap_iff_apply_eq b (p := (x, o))).2
    (((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 hx).trans hc.symm)

/-- **The orbit functor matches the anchors.** An arrow `a` of `G ⋉ O` with source `o` is sent
by the orbit functor `ι_O : G ⋉ O ⥤ T*G` to an arrow with source `ι_O(o) = μ(x)`, for every point
`(x, o)` of `W_O` over `o`. -/
theorem left_mapTotal_orbitFunctor
    (a : Quiver.Total (ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)))
    (p : OrbitFiberProduct μ c b)
    (hp : a.left = ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p)) :
    ((CotangentGroupoid.orbitFunctor c).toPrefunctor.mapTotal a).left =
      ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul p.val.1) := by
  -- The orbit map at `o` is `μ(x)`, by the defining equation of `W_O`.
  have hι := (components_eq_orbitMap_iff_apply_eq b).1 p.property
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.val.2
  rw [Prefunctor.mapTotal_left, hp]
  simp [CotangentGroupoid.orbitFunctor_eq_map, hι, ← hg]

/-- **The action of `G ⋉ O` on `W_O` is the restriction of the action of `T*G` on `M`.** For an
arrow `a` of `G ⋉ O` with source `o` and a point `(x, o)` of `W_O`, the first component of
`a · (x, o)` is `ι_O(a) · x`, the action on `M` along `μ` of the image of `a` under the orbit
functor `ι_O : G ⋉ O ⥤ T*G`. -/
theorem fst_act_orbitFiberProduct
    (a : Quiver.Total (ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)))
    (p : OrbitFiberProduct μ c b)
    (hp : a.left = ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p)) :
    letI := h.orbitFiberProductMulAction c b
    (GroupoidAction.act
        (p := fun q ↦ ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b q)) a p hp).val.1 =
      GroupoidAction.act (p := fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x))
        ((CotangentGroupoid.orbitFunctor c).toPrefunctor.mapTotal a) p.val.1
        (h.left_mapTotal_orbitFunctor b a p hp) := by
  let _ := h.orbitFiberProductMulAction c b
  simp only [GroupoidAction.act_actionCategory, coe_smul_orbitFiberProduct, Prod.smul_fst,
    Prefunctor.mapTotal_hom, Functor.toPrefunctor_map, CotangentGroupoid.orbitFunctor_map_hom]

/-! ### Isotropy quotients -/

/-- **The isotropy quotients of `G ⋉ O` acting on `W_O` are those of `T*G` acting on `M`.** At a
point `o` of the coadjoint orbit, with `c' = ι_O(o)`, the orbit space of the isotropy group of
`G ⋉ O` at `o` acting on the fibre of `pr_O : W_O → O` over `o` is the orbit space
`Z_(c') / Γ_(c')` of the isotropy group of the cotangent groupoid at `c'` acting on the level
`μ⁻¹(c')`, by `[(x, o)] ↦ [x]`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv_mk`). Both
isotropy groups act through the coadjoint stabilizer of `c'`, which fixes `o` because `ι_O` is
injective. -/
def orbitFiberProductIsotropyQuotientEquiv
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') :
    letI := h.orbitFiberProductMulAction c b
    GroupoidAction.IsotropyQuotient
        (ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer c))
        (fun p ↦ ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p))
        (ActionCategory.objEquiv G _ o) ≃
      GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c') :=
  letI := h.orbitFiberProductMulAction c b
  Equiv.ofBijective
    (GroupoidAction.isotropyQuotientLift
      (fun p ↦ Quotient.mk'' ⟨p.val.val.1, h.anchor_fst_eq_objOf b p.val p.property hc⟩)
      fun φ p ↦ by
        refine (GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq
          (CotangentGroupoid.momentHom μ h.apply_smul) _ _).2 ⟨φ.hom⁻¹, ?_⟩
        dsimp only
        rw [GroupoidAction.coe_fiberMap_actionCategory, coe_smul_orbitFiberProduct, Prod.smul_fst,
          inv_smul_smul])
    ⟨by
      intro q q' hqq'
      obtain ⟨p, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨p', rfl⟩ := Quotient.mk''_surjective q'
      rw [GroupoidAction.isotropyQuotientLift_mk, GroupoidAction.isotropyQuotientLift_mk] at hqq'
      obtain ⟨g, hg⟩ := (GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq
        (CotangentGroupoid.momentHom μ h.apply_smul) _ _).1 hqq'
      have hμ : μ p.val.val.1 = c' := (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1
        (h.anchor_fst_eq_objOf b p.val p.property hc)
      have hμ' : μ p'.val.val.1 = c' := (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1
        (h.anchor_fst_eq_objOf b p'.val p'.property hc)
      -- `g` carries `x ∈ μ⁻¹(c')` into `μ⁻¹(c')`, so it fixes `c' = ι_O(o)`, hence fixes `o`.
      have ho : g • o = o := (coadjointRepresentation ℝ I G).orbitMap_injective c (by
        rw [Representation.orbitMap_smul, hc, ← hμ, ← h.apply_smul, hg, hμ', hμ])
      refine (GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq
        (h.orbitFiberProductSnd c b) _ _).2 ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
      · rw [coe_smul_orbitFiberProduct, Prod.smul_fst]
        exact hg
      · rw [coe_smul_orbitFiberProduct, Prod.smul_snd, h.snd_eq_of_objEquiv_eq b _ p.property,
          h.snd_eq_of_objEquiv_eq b _ p'.property, ho],
    by
      intro q
      obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
      refine ⟨Quotient.mk''
        ⟨⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩,
          congrArg (ActionCategory.objEquiv G _) (h.orbitFiberProductSnd_apply b _)⟩, ?_⟩
      rw [GroupoidAction.isotropyQuotientLift_mk]⟩

/-- `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv` sends
the isotropy orbit of `(x, o)` to the isotropy orbit of `x`. -/
@[simp]
theorem orbitFiberProductIsotropyQuotientEquiv_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (p : {p : OrbitFiberProduct μ c b // ActionCategory.objEquiv G _
      (h.orbitFiberProductSnd c b p) = ActionCategory.objEquiv G _ o}) :
    letI := h.orbitFiberProductMulAction c b
    h.orbitFiberProductIsotropyQuotientEquiv b o hc (Quotient.mk'' p) =
      Quotient.mk'' ⟨p.val.val.1, h.anchor_fst_eq_objOf b p.val p.property hc⟩ :=
  letI := h.orbitFiberProductMulAction c b
  GroupoidAction.isotropyQuotientLift_mk _ _ p

/-- The inverse of
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv` sends the
isotropy orbit of `x ∈ μ⁻¹(c')` to the isotropy orbit of `(x, o)`. -/
@[simp]
theorem orbitFiberProductIsotropyQuotientEquiv_symm_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
      (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c'}) :
    letI := h.orbitFiberProductMulAction c b
    (h.orbitFiberProductIsotropyQuotientEquiv b o hc).symm (Quotient.mk'' x) =
      Quotient.mk''
        ⟨⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩,
          congrArg (ActionCategory.objEquiv G _) (h.orbitFiberProductSnd_apply b _)⟩ := by
  let _ := h.orbitFiberProductMulAction c b
  rw [Equiv.symm_apply_eq, orbitFiberProductIsotropyQuotientEquiv_mk]

/-! ### The orbit space of `W_O` -/

/-- **The preimage of a coadjoint orbit modulo `G` is the reduced space at any of its points.**
For every point `o` of the coadjoint orbit `O`, with `c' = ι_O(o)`, the orbit space `W_O / G` of
the orbit fibre product, which parametrizes `μ⁻¹(O) / G`, is in bijection with the orbit space
`Z_(c') / Γ_(c')` of the cotangent groupoid action at `c'`, that is `μ⁻¹(c') / G_(c')`: the
`G`-orbit of `(x, o)`, `x ∈ μ⁻¹(c')`, goes to the isotropy orbit of `x`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient_mk`).
It is the composite of the identification of `W_O / G` with the isotropy quotient of `G ⋉ O` at
`o` (`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`), as `G` acts transitively on
`O`, with `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv`. -/
def orbitFiberProductQuotientEquivIsotropyQuotient
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') :
    letI := h.orbitFiberProductMulAction c b
    MulAction.orbitRel.Quotient G (OrbitFiberProduct μ c b) ≃
      GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c') :=
  letI := h.orbitFiberProductMulAction c b
  (GroupoidAction.isotropyQuotientEquivOrbitRelQuotient (h.orbitFiberProductSnd c b) o).symm.trans
    (h.orbitFiberProductIsotropyQuotientEquiv b o hc)

/-- `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`
sends the `G`-orbit of `(x, o)`, for `x ∈ μ⁻¹(c')`, to the isotropy orbit of `x`. -/
@[simp]
theorem orbitFiberProductQuotientEquivIsotropyQuotient_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
      (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c'}) :
    letI := h.orbitFiberProductMulAction c b
    h.orbitFiberProductQuotientEquivIsotropyQuotient b o hc
        (Quotient.mk''
          ⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩) =
      Quotient.mk'' x := by
  let _ := h.orbitFiberProductMulAction c b
  refine (congrArg (h.orbitFiberProductIsotropyQuotientEquiv b o hc)
    (GroupoidAction.isotropyQuotientEquivOrbitRelQuotient_symm_mk (y := o)
      (h.orbitFiberProductSnd c b) _ (h.orbitFiberProductSnd_apply b ⟨(x.val, o), _⟩))).trans ?_
  rw [orbitFiberProductIsotropyQuotientEquiv_mk]

/-- The inverse of
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`
sends the isotropy orbit of `x ∈ μ⁻¹(c')` to the `G`-orbit of `(x, o)`. -/
@[simp]
theorem orbitFiberProductQuotientEquivIsotropyQuotient_symm_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
      (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c'}) :
    letI := h.orbitFiberProductMulAction c b
    (h.orbitFiberProductQuotientEquivIsotropyQuotient b o hc).symm (Quotient.mk'' x) =
      Quotient.mk''
        ⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩ := by
  let _ := h.orbitFiberProductMulAction c b
  rw [Equiv.symm_apply_eq, orbitFiberProductQuotientEquivIsotropyQuotient_mk]

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
