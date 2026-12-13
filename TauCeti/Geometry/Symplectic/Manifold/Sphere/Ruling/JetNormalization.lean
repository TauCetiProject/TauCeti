/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Normalization
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Incidence

/-!
# The jet normalization of incident ruling spheres for the product structure

For the product `J₀ = i × i` of the complex structures of the two factors of `S² × S²` and a base
point `p₀` of the Riemann sphere, the incident pairs of ruling spheres are the pairs
`(z ↦ (a • z, b • p₀), w ↦ (a • p₀, b • w))` for `a`, `b` in `PSL(2, ℂ)`
(`TauCeti.pslProdHomeomorphRulingIncidence`). The pairs whose parameters `a`, `b` are rotations,
in `PSU(2)`, are the orbit of the standard pair under the rotations `SO(3) × SO(3)` of the two
factors; they form the subspace `TauCeti.rulingIncidenceRotations p₀`, which is homeomorphic to
`SO(3) × SO(3)` (`TauCeti.rulingIncidenceRotationsHomeomorph`).

This file deforms the whole fibre onto these rotated pairs, keeping them fixed, by applying to both
parameters the jet normalization at `p₀`
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt`). That deformation keeps the
images `a • p₀` and `b • p₀`; read through a rotation `k` carrying `0` to `p₀`, it normalizes the
derivatives of `a k` and `b k` at `0` and contracts their covariant second derivatives. On the
incidence fibre it therefore

* keeps the common value `u p₀ = v p₀ = (a • p₀, b • p₀)` of the two spheres at every time
  (`TauCeti.coe_rulingIncidenceJetNormalization_fst_apply_self`), so it is a deformation over the
  point of `S² × S²` where the two spheres meet;
* keeps the image of each sphere, the horizontal leaf `S² × {b • p₀}` and the vertical leaf
  `{a • p₀} × S²`, and only changes their parametrizations
  (`TauCeti.range_coe_rulingIncidenceJetNormalization_fst`);
* ends at a rotated pair with the same incidence point and the same leaves
  (`TauCeti.coe_rulingIncidenceJetNormalizationRetraction_fst_apply_self`,
  `TauCeti.range_coe_rulingIncidenceJetNormalizationRetraction_fst`);
* fixes the rotated pairs throughout
  (`TauCeti.rulingIncidenceJetNormalizationRetraction_of_mem`).

So `rulingIncidenceJetNormalization p₀` is a strong deformation retraction of the fibre over `J₀`
onto `SO(3) × SO(3)`, relative to the rotated pairs and preserving the incidence point. The polar
deformation of `PSL(2, ℂ)` behind `TauCeti.rulingIncidenceProdHomotopyEquiv` also fixes the
rotations, but in general it moves the images of `p₀`, and with them the incidence point and the
leaves.

## Main definitions

* `TauCeti.rulingIncidenceRotations p₀`: the incident pairs of ruling spheres of the product
  structure parametrized by two rotations.
* `TauCeti.rulingIncidenceRotationsHomeomorph p₀`: the homeomorphism of these pairs with
  `SO(3) × SO(3)`.
* `TauCeti.rulingIncidenceJetNormalizationRetraction p₀`: the retraction of the fibre onto the
  rotated pairs.
* `TauCeti.rulingIncidenceJetNormalization p₀`: the deformation of the fibre, relative to the
  rotated pairs, from the identity to that retraction.

## Main results

* `TauCeti.rulingIncidenceJetNormalization_pslProdHomeomorphRulingIncidence`: the deformation
  applies the jet normalization at `p₀` to both parameters.
* `TauCeti.coe_rulingIncidenceJetNormalization_fst_apply_self`: it keeps the incidence point.
* `TauCeti.range_coe_rulingIncidenceJetNormalization_fst`,
  `TauCeti.range_coe_rulingIncidenceJetNormalization_snd`: it keeps the images of the two spheres.
* `TauCeti.rulingIncidenceJetNormalizationRetraction_mem_rulingIncidenceRotations`,
  `TauCeti.rulingIncidenceJetNormalizationRetraction_of_mem`: the retraction lands in the rotated
  pairs and fixes them.
* `TauCeti.coe_rulingIncidenceJetNormalizationRetraction_fst_apply_self`,
  `TauCeti.range_coe_rulingIncidenceJetNormalizationRetraction_fst`,
  `TauCeti.range_coe_rulingIncidenceJetNormalizationRetraction_snd`: the retraction keeps the
  incidence point and the images of the two spheres.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the symplectomorphism group of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, §9.4 and Section 9.5 (the deformation of the
  reparametrizations of a ruling sphere onto the rotations, and the symplectomorphism group of
  `S² × S²`).
-/

public section

noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup Matrix.specialUnitaryGroup Set unitInterval
open scoped Manifold ContinuousMap MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

variable (p₀ : OnePoint ℂ)

/-! ### The rotated pairs -/

/-- **The rotated incident pairs of ruling spheres.** For the product structure, the incident pairs
`(z ↦ (a • z, b • p₀), w ↦ (a • p₀, b • w))` whose parameters `a` and `b` are rotations of the
Riemann sphere, in `PSU(2)`. -/
def rulingIncidenceRotations :
    Set (rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :=
  pslProdHomeomorphRulingIncidence p₀ ''
    ((toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range ×ˢ
      (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range)

variable {p₀} in
/-- An incident pair lies in `TauCeti.rulingIncidenceRotations p₀` exactly when both of its
Möbius parameters are rotations. -/
theorem mem_rulingIncidenceRotations_iff
    {e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀} :
    e ∈ rulingIncidenceRotations p₀ ↔
      ((pslProdHomeomorphRulingIncidence p₀).symm e).1 ∈
          (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range ∧
        ((pslProdHomeomorphRulingIncidence p₀).symm e).2 ∈
          (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range := by
  rw [rulingIncidenceRotations, Homeomorph.image_eq_preimage_symm, Set.mem_preimage,
    Set.mem_prod, SetLike.mem_coe, SetLike.mem_coe]

/-- The pair of leaves parametrized by `(a, b)` is rotated exactly when `a` and `b` are
rotations. -/
@[simp]
theorem pslProdHomeomorphRulingIncidence_mem_rulingIncidenceRotations_iff
    {g : PSL(2, ℂ) × PSL(2, ℂ)} :
    pslProdHomeomorphRulingIncidence p₀ g ∈ rulingIncidenceRotations p₀ ↔
      g.1 ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range ∧
        g.2 ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range := by
  rw [mem_rulingIncidenceRotations_iff, Homeomorph.symm_apply_apply]

/-- **The rotated incident pairs form a copy of `SO(3) × SO(3)`**, through the parametrization by
pairs of rotations and `PSU(2) ≅ SO(3)`. -/
def rulingIncidenceRotationsHomeomorph :
    rulingIncidenceRotations p₀ ≃ₜ
      specialOrthogonalGroup (Fin 3) ℝ × specialOrthogonalGroup (Fin 3) ℝ :=
  ((pslProdHomeomorphRulingIncidence p₀).image _).symm.trans
    ((Homeomorph.Set.prod _ _).trans
      (SU2.psuEquivSO3.toHomeomorph.prodCongr SU2.psuEquivSO3.toHomeomorph))

/-- The inverse of `TauCeti.rulingIncidenceRotationsHomeomorph p₀` sends a pair of rotations
`(R, S)` of `SO(3)` to the pair of leaves parametrized by the corresponding elements of `PSU(2)`. -/
@[simp]
theorem coe_rulingIncidenceRotationsHomeomorph_symm_apply
    (R S : specialOrthogonalGroup (Fin 3) ℝ) :
    ((rulingIncidenceRotationsHomeomorph p₀).symm (R, S) :
        rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) =
      pslProdHomeomorphRulingIncidence p₀
        ((SU2.psuEquivSO3.symm R : PSL(2, ℂ)), (SU2.psuEquivSO3.symm S : PSL(2, ℂ))) := by
  -- `rulingIncidenceRotations p₀` is the image set of `Homeomorph.image`; unfolding it lets the
  -- inverse be computed through the lemmas of each wrapper.
  unfold rulingIncidenceRotationsHomeomorph rulingIncidenceRotations
  rw [Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm, Homeomorph.image_apply_coe, Homeomorph.prodCongr_symm,
    Homeomorph.coe_prodCongr, ContinuousMulEquiv.symm_toHomeomorph,
    ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass,
    Homeomorph.Set.prod_symm_apply_coe, Prod.map_fst, Prod.map_snd]

/-! ### The deformation onto the rotated pairs -/

/-- **The jet normalization retraction of the incidence fibre.** For the product structure, it
sends the incident pair parametrized by `(a, b)` to the rotated pair parametrized by the jet
normalization retractions at `p₀` of `a` and `b`. -/
def rulingIncidenceJetNormalizationRetraction :
    C(rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀,
      rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) where
  toFun e := pslProdHomeomorphRulingIncidence p₀
    ((jetNormalizationRetractionAt p₀ ((pslProdHomeomorphRulingIncidence p₀).symm e).1 :
        PSL(2, ℂ)),
      (jetNormalizationRetractionAt p₀ ((pslProdHomeomorphRulingIncidence p₀).symm e).2 :
        PSL(2, ℂ)))
  continuous_toFun := by fun_prop

/-- The jet normalization retraction of the incidence fibre in the parametrization by pairs of
Möbius transformations. -/
@[simp]
theorem rulingIncidenceJetNormalizationRetraction_pslProdHomeomorphRulingIncidence
    (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    rulingIncidenceJetNormalizationRetraction p₀ (pslProdHomeomorphRulingIncidence p₀ g) =
      pslProdHomeomorphRulingIncidence p₀
        ((jetNormalizationRetractionAt p₀ g.1 : PSL(2, ℂ)),
          (jetNormalizationRetractionAt p₀ g.2 : PSL(2, ℂ))) := by
  simp [rulingIncidenceJetNormalizationRetraction]

/-- **The jet normalization retraction lands in the rotated pairs.** -/
theorem rulingIncidenceJetNormalizationRetraction_mem_rulingIncidenceRotations
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    rulingIncidenceJetNormalizationRetraction p₀ e ∈ rulingIncidenceRotations p₀ :=
  (pslProdHomeomorphRulingIncidence_mem_rulingIncidenceRotations_iff p₀).2
    ⟨(jetNormalizationRetractionAt p₀ _).property, (jetNormalizationRetractionAt p₀ _).property⟩

/-- **The jet normalization of the incidence fibre.** For the product structure, the deformation
of the incident pairs of ruling spheres that applies the jet normalization at `p₀`
(`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopyAt`) to both Möbius parameters. It
runs from the identity to `TauCeti.rulingIncidenceJetNormalizationRetraction p₀`, fixes the rotated
pairs throughout, and at every time keeps the incidence point and the images of the two spheres:
it is a strong deformation retraction of the fibre onto `SO(3) × SO(3)` over the incidence
point. -/
def rulingIncidenceJetNormalization :
    ContinuousMap.HomotopyRel
      (ContinuousMap.id (rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
        (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀))
      (rulingIncidenceJetNormalizationRetraction p₀) (rulingIncidenceRotations p₀) where
  toFun x := pslProdHomeomorphRulingIncidence p₀
    (jetNormalizationHomotopyAt p₀ (x.1, ((pslProdHomeomorphRulingIncidence p₀).symm x.2).1),
      jetNormalizationHomotopyAt p₀ (x.1, ((pslProdHomeomorphRulingIncidence p₀).symm x.2).2))
  continuous_toFun := by fun_prop
  map_zero_left e := by
    simp only [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.id_apply, Prod.mk.eta,
      Homeomorph.apply_symm_apply]
  map_one_left e := by
    simp only [ContinuousMap.HomotopyWith.apply_one, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, rulingIncidenceJetNormalizationRetraction]
  prop' t e he := by
    rw [mem_rulingIncidenceRotations_iff] at he
    simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply,
      (jetNormalizationHomotopyAt p₀).eq_fst t he.1, (jetNormalizationHomotopyAt p₀).eq_fst t he.2,
      Prod.mk.eta, Homeomorph.apply_symm_apply]

private theorem rulingIncidenceJetNormalization_apply (t : I)
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    rulingIncidenceJetNormalization p₀ (t, e) =
      pslProdHomeomorphRulingIncidence p₀
        (jetNormalizationHomotopyAt p₀ (t, ((pslProdHomeomorphRulingIncidence p₀).symm e).1),
          jetNormalizationHomotopyAt p₀ (t, ((pslProdHomeomorphRulingIncidence p₀).symm e).2)) :=
  (rfl)

/-- **The jet normalization of the incidence fibre applies the jet normalization at `p₀` to both
parameters.** -/
@[simp]
theorem rulingIncidenceJetNormalization_pslProdHomeomorphRulingIncidence (t : I)
    (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    rulingIncidenceJetNormalization p₀ (t, pslProdHomeomorphRulingIncidence p₀ g) =
      pslProdHomeomorphRulingIncidence p₀
        (jetNormalizationHomotopyAt p₀ (t, g.1), jetNormalizationHomotopyAt p₀ (t, g.2)) := by
  rw [rulingIncidenceJetNormalization_apply, Homeomorph.symm_apply_apply]

/-- **The jet normalization of the incidence fibre keeps the incidence point**: at every time the
two spheres still meet at `p₀` in the point where the original spheres met. -/
@[simp]
theorem coe_rulingIncidenceJetNormalization_fst_apply_self (t : I)
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    (rulingIncidenceJetNormalization p₀ (t, e) :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 p₀ =
      (e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 p₀ := by
  obtain ⟨g, rfl⟩ := (pslProdHomeomorphRulingIncidence p₀).surjective e
  simp

/-- The image of the horizontal sphere `z ↦ (a • z, b • p₀)` of `TauCeti.rulingLeafPair p₀ (a, b)`
is the leaf `S² × {b • p₀}`, whatever `a`. -/
private theorem range_coe_rulingLeafPair_fst (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    range (rulingLeafPair p₀ g).1 = range fun z : OnePoint ℂ ↦ (z, g.2 • p₀) := by
  rw [coe_rulingLeafPair_fst]
  exact (MulAction.surjective g.1).range_comp fun z ↦ (z, g.2 • p₀)

/-- The image of the vertical sphere `w ↦ (a • p₀, b • w)` of `TauCeti.rulingLeafPair p₀ (a, b)`
is the leaf `{a • p₀} × S²`, whatever `b`. -/
private theorem range_coe_rulingLeafPair_snd (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    range (rulingLeafPair p₀ g).2 = range fun w : OnePoint ℂ ↦ (g.1 • p₀, w) := by
  rw [coe_rulingLeafPair_snd]
  exact (MulAction.surjective g.2).range_comp fun w ↦ (g.1 • p₀, w)

/-- **The jet normalization of the incidence fibre keeps the image of the first sphere**, the
horizontal leaf through the incidence point: it only reparametrizes the sphere. -/
@[simp]
theorem range_coe_rulingIncidenceJetNormalization_fst (t : I)
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    range (rulingIncidenceJetNormalization p₀ (t, e) :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 =
      range (e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 := by
  obtain ⟨g, rfl⟩ := (pslProdHomeomorphRulingIncidence p₀).surjective e
  rw [rulingIncidenceJetNormalization_pslProdHomeomorphRulingIncidence,
    coe_pslProdHomeomorphRulingIncidence_apply, coe_pslProdHomeomorphRulingIncidence_apply,
    range_coe_rulingLeafPair_fst, range_coe_rulingLeafPair_fst, jetNormalizationHomotopyAt_smul]

/-- **The jet normalization of the incidence fibre keeps the image of the second sphere**, the
vertical leaf through the incidence point: it only reparametrizes the sphere. -/
@[simp]
theorem range_coe_rulingIncidenceJetNormalization_snd (t : I)
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    range (rulingIncidenceJetNormalization p₀ (t, e) :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).2 =
      range (e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).2 := by
  obtain ⟨g, rfl⟩ := (pslProdHomeomorphRulingIncidence p₀).surjective e
  rw [rulingIncidenceJetNormalization_pslProdHomeomorphRulingIncidence,
    coe_pslProdHomeomorphRulingIncidence_apply, coe_pslProdHomeomorphRulingIncidence_apply,
    range_coe_rulingLeafPair_snd, range_coe_rulingLeafPair_snd, jetNormalizationHomotopyAt_smul]

/-! ### The retraction onto the rotated pairs -/

/-- **The jet normalization retraction of the incidence fibre fixes the rotated pairs.** -/
theorem rulingIncidenceJetNormalizationRetraction_of_mem
    {e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀}
    (he : e ∈ rulingIncidenceRotations p₀) :
    rulingIncidenceJetNormalizationRetraction p₀ e = e :=
  ((rulingIncidenceJetNormalization p₀).fst_eq_snd he).symm

/-- **The jet normalization retraction of the incidence fibre keeps the incidence point.** -/
@[simp]
theorem coe_rulingIncidenceJetNormalizationRetraction_fst_apply_self
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    (rulingIncidenceJetNormalizationRetraction p₀ e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 p₀ =
      (e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 p₀ := by
  have h := coe_rulingIncidenceJetNormalization_fst_apply_self p₀ 1 e
  rwa [ContinuousMap.HomotopyWith.apply_one] at h

/-- **The jet normalization retraction of the incidence fibre keeps the image of the first
sphere**, the horizontal leaf through the incidence point. -/
@[simp]
theorem range_coe_rulingIncidenceJetNormalizationRetraction_fst
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    range (rulingIncidenceJetNormalizationRetraction p₀ e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 =
      range (e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).1 := by
  have h := range_coe_rulingIncidenceJetNormalization_fst p₀ 1 e
  rwa [ContinuousMap.HomotopyWith.apply_one] at h

/-- **The jet normalization retraction of the incidence fibre keeps the image of the second
sphere**, the vertical leaf through the incidence point. -/
@[simp]
theorem range_coe_rulingIncidenceJetNormalizationRetraction_snd
    (e : rulingIncidence ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) p₀) :
    range (rulingIncidenceJetNormalizationRetraction p₀ e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).2 =
      range (e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)).2 := by
  have h := range_coe_rulingIncidenceJetNormalization_snd p₀ 1 e
  rwa [ContinuousMap.HomotopyWith.apply_one] at h

end TauCeti
