/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.LevelSpace
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Change of level for the adelic quotients for `GL₂` over `ℚ`

Let `X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)` be the level space of a subgroup `U` of `GL₂(𝔸_f)`
(`TauCeti.AdelicExamples.GL2.LevelSpace`). For `U' ≤ U` this file defines the change-of-level map
`X_{U'} → X_U`, `[z, a] ↦ [z, a]`, and for `h ∈ GL₂(𝔸_f)` the right translation
`X_U ≃ X_{h⁻¹Uh}`, `[z, a] ↦ [z, ah]`.

The change-of-level map is a continuous open surjection, functorial in the level, and its fibres are
finite when `U'` has finite index in `U`, in particular when `U'` is open and `U` is compact. On
components it is induced by the action of `GL₂(ℚ)^+` on `ℍ`: if `g' = q g u` with `q ∈ GL₂(ℚ)^+` and
`u ∈ U`, then it maps the component `Γ_{g',U'}\ℍ` of `X_{U'}` to the component `Γ_{g,U}\ℍ` of `X_U`
by `z ↦ q⁻¹ z`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.levelMap`: the map `X_{U'} → X_U` for `U' ≤ U`.
* `TauCeti.AdelicExamples.GL2.translate`: the homeomorphism `X_U ≃ X_{h⁻¹Uh}`.

## Main results

* `TauCeti.AdelicExamples.GL2.isOpenQuotientMap_levelMap`: the change-of-level map is an open
  quotient map.
* `TauCeti.AdelicExamples.GL2.finite_preimage_levelMap`: its fibres are finite for `U'` open and `U`
  compact.
* `TauCeti.AdelicExamples.GL2.levelMap_componentMap_mul_mul`: its effect on components.
* `TauCeti.AdelicExamples.GL2.levelMap_translate`: right translation commutes with change of level.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57, and the maps `Sh_{K'} → Sh_K` and `T(g)`, p. 58.
-/

public noncomputable section

open IsDedekindDomain Matrix MulAction Topology
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

variable {U U' U'' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-! ### The projection onto the level space -/

variable (U) in
/-- The projection `ℍ × GL₂(𝔸_f) → X_U` is an open quotient map: its fibres are the orbits of
`GL₂(ℚ)^+ × U`, which acts by homeomorphisms. -/
theorem isOpenQuotientMap_mk_levelSetoid :
    IsOpenQuotientMap (Quotient.mk (levelSetoid U)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun W hW ↦
    isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_⟩
  let φ := GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)
  let ψ := GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
  have key : @Quotient.mk' _ (levelSetoid U) ⁻¹' (Quotient.mk (levelSetoid U) '' W) =
      ⋃ q ∈ GLPos (Fin 2) ℚ, ⋃ u ∈ U, (fun x : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ) ↦
        (φ q • x.1, ψ q * x.2 * u)) ⁻¹' W := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨q, hq, u, hu, h₁, h₂⟩ := (levelSetoid_def U).1 (Quotient.exact hyx.symm)
      exact ⟨q, hq, u, hu, by rwa [← h₁, ← h₂]⟩
    · rintro ⟨q, hq, u, hu, hx⟩
      exact ⟨_, hx, (Quotient.sound ((levelSetoid_def U).2 ⟨q, hq, u, hu, rfl, rfl⟩)).symm⟩
  rw [key]
  exact isOpen_biUnion fun q _ ↦ isOpen_biUnion fun u _ ↦ hW.preimage <|
    ((continuous_const_smul _).comp continuous_fst).prodMk
      ((continuous_const.mul continuous_snd).mul continuous_const)

/-! ### Change of level -/

/-- The relation defining the level space grows with the level. -/
theorem levelSetoid_mono (h : U' ≤ U) : levelSetoid U' ≤ levelSetoid U := by
  intro x y hxy
  obtain ⟨q, hq, u, hu, h₁, h₂⟩ := (levelSetoid_def U').1 hxy
  exact (levelSetoid_def U).2 ⟨q, hq, u, h hu, h₁, h₂⟩

/-- **The change-of-level map** `X_{U'} → X_U` for `U' ≤ U`, sending the class of `(z, a)` to the
class of `(z, a)`. -/
def levelMap (h : U' ≤ U) : LevelSpace U' → LevelSpace U :=
  Setoid.map_of_le (levelSetoid_mono h)

/-- The change-of-level map sends the class of `x` to the class of `x`. -/
@[simp]
theorem levelMap_mk (h : U' ≤ U) (x : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    levelMap h (Quotient.mk _ x) = Quotient.mk _ x :=
  (rfl)

/-- The change-of-level map from a level to itself is the identity. -/
@[simp]
theorem levelMap_self (h : U ≤ U) : levelMap h = id := by
  ext ⟨x⟩
  exact levelMap_mk h x

/-- Change of level is transitive. -/
@[simp]
theorem levelMap_levelMap (h : U' ≤ U) (h' : U'' ≤ U') (x : LevelSpace U'') :
    levelMap h (levelMap h' x) = levelMap (h'.trans h) x := by
  induction x using Quotient.inductionOn with | _ x
  simp

/-- The composite of two change-of-level maps is a change-of-level map. -/
theorem levelMap_comp_levelMap (h : U' ≤ U) (h' : U'' ≤ U') :
    levelMap h ∘ levelMap h' = levelMap (h'.trans h) :=
  funext (levelMap_levelMap h h')

/-- **The change-of-level map is an open quotient map.** -/
theorem isOpenQuotientMap_levelMap (h : U' ≤ U) : IsOpenQuotientMap (levelMap h) := by
  have hc : Continuous (levelMap h) := continuous_quotient_mk'.quotient_lift _
  refine ⟨Setoid.map_of_le_surjective _, hc, fun W hW ↦ ?_⟩
  -- The image of `W` is the image in `X_U` of the preimage of `W` in `ℍ × GL₂(𝔸_f)`.
  rw [← Set.image_preimage_eq W (isOpenQuotientMap_mk_levelSetoid U').surjective, Set.image_image]
  exact (isOpenQuotientMap_mk_levelSetoid U).isOpenMap _
    (hW.preimage (isOpenQuotientMap_mk_levelSetoid U').continuous)

/-- The change-of-level map is surjective. -/
theorem levelMap_surjective (h : U' ≤ U) : Function.Surjective (levelMap h) :=
  (isOpenQuotientMap_levelMap h).surjective

/-- The change-of-level map is continuous. -/
@[fun_prop]
theorem continuous_levelMap (h : U' ≤ U) : Continuous (levelMap h) :=
  (isOpenQuotientMap_levelMap h).continuous

/-- The fibre of the change-of-level map over the class of `(z, a)` consists of the classes of
`(z, a u)` for `u ∈ U`. -/
theorem levelMap_eq_mk_iff (h : U' ≤ U) {x : LevelSpace U'} {z : ℍ}
    {a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    levelMap h x = Quotient.mk _ (z, a) ↔ ∃ u ∈ U, Quotient.mk _ (z, a * u) = x := by
  constructor
  · induction x using Quotient.inductionOn with | _ x
    intro hx
    obtain ⟨q, hq, u, hu, h₁, h₂⟩ := (levelSetoid_def U).1 (Quotient.exact hx)
    dsimp only at h₁ h₂
    refine ⟨u⁻¹, inv_mem hu, Quotient.sound ((levelSetoid U').symm ?_)⟩
    exact (levelSetoid_def U').2 ⟨q, hq, 1, one_mem _, h₁, by simp [h₂]⟩
  · rintro ⟨u, hu, rfl⟩
    refine Quotient.sound ((levelSetoid U).symm ?_)
    exact (levelSetoid_def U).2 ⟨1, one_mem _, u, hu, by simp, by simp⟩

/-- **The change-of-level map has finite fibres** when `U'` has finite index in `U`. -/
theorem finite_preimage_levelMap_of_isFiniteRelIndex (h : U' ≤ U) [U'.IsFiniteRelIndex U]
    (x : LevelSpace U) : (levelMap h ⁻¹' {x}).Finite := by
  obtain ⟨⟨z, a⟩, rfl⟩ := Quotient.exists_rep x
  have : (U'.subgroupOf U).FiniteIndex := inferInstance
  have : Finite (U ⧸ U'.subgroupOf U) := inferInstance
  -- The class of `(z, a u)` in `X_{U'}` depends only on the coset `u U'`.
  let f : U ⧸ U'.subgroupOf U → LevelSpace U' :=
    Quotient.lift (fun u ↦ Quotient.mk (levelSetoid U') (z, a * u)) fun u v huv ↦
      Quotient.sound <| (levelSetoid_def U').2 ⟨1, one_mem _, (u⁻¹ * v : U),
        Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 huv), by simp, by simp⟩
  refine (Set.finite_range f).subset fun y hy ↦ ?_
  obtain ⟨u, hu, rfl⟩ := (levelMap_eq_mk_iff h).1 hy
  exact ⟨QuotientGroup.mk ⟨u, hu⟩, rfl⟩

/-- **The change-of-level map has finite fibres** when `U'` is open and `U` is compact. -/
theorem finite_preimage_levelMap (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U' : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (h : U' ≤ U) (x : LevelSpace U) :
    (levelMap h ⁻¹' {x}).Finite :=
  have : U'.IsFiniteRelIndex U := ⟨Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU' hU⟩
  finite_preimage_levelMap_of_isFiniteRelIndex h x

/-! ### Change of level on components -/

/-- The component maps are compatible with the change-of-level map and the natural map
`Γ_{g,U'}\ℍ → Γ_{g,U}\ℍ`. -/
@[simp]
theorem levelMap_componentMap (h : U' ≤ U) (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (x : orbitRel.Quotient (componentGroupReal U' g) ℍ) :
    levelMap h (componentMap U' g x) = componentMap U g (Setoid.map_of_le
      (MulAction.orbitRel_le_of_subgroup_le (X := ℍ) (componentGroupReal_mono h g)) x) := by
  induction x using Quotient.inductionOn with | _ z
  rw [componentMap_mk, levelMap_mk]
  exact (componentMap_mk U g z).symm

/-- **Change of level on components.** If `g' = q g u` with `q ∈ GL₂(ℚ)^+` and `u ∈ U`, then the
change-of-level map sends the point of the component `Γ_{g',U'}\ℍ` represented by `z` to the point
of the component `Γ_{g,U}\ℍ` represented by `q⁻¹ z`. -/
theorem levelMap_componentMap_mul_mul (h : U' ≤ U) (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    {q : GL (Fin 2) ℚ} (hq : q ∈ GLPos (Fin 2) ℚ) {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hu : u ∈ U) (z : ℍ) :
    levelMap h (componentMap U'
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * g * u)
        (Quotient.mk _ z)) =
      componentMap U g
        (Quotient.mk _ ((GeneralLinearGroup.map (algebraMap ℚ ℝ) q)⁻¹ • z)) := by
  rw [componentMap_mk, levelMap_mk, componentMap_mk]
  refine Quotient.sound ((levelSetoid U).symm ?_)
  exact (levelSetoid_def U).2 ⟨q, hq, u, hu, (smul_inv_smul _ z).symm, rfl⟩

/-! ### Right translation -/

/-- Right translation by `h` carries the relation at level `U` to the relation at level `U'` when
`h⁻¹ U h ≤ U'`. -/
private theorem levelSetoid_mul_right {h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hU : ∀ u ∈ U, h⁻¹ * u * h ∈ U') {x y : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hxy : levelSetoid U x y) : levelSetoid U' (x.1, x.2 * h) (y.1, y.2 * h) := by
  obtain ⟨q, hq, u, hu, h₁, h₂⟩ := (levelSetoid_def U).1 hxy
  exact (levelSetoid_def U').2 ⟨q, hq, _, hU u hu, h₁, by simp [h₂, mul_assoc]⟩

variable (U) in
/-- **Right translation** `X_U ≃ X_{h⁻¹Uh}`, sending the class of `(z, a)` to the class of
`(z, ah)`. -/
def translate (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    LevelSpace U ≃ₜ LevelSpace (U.map (MulAut.conj h⁻¹ : _ →* _)) where
  toFun := Quotient.map (fun x ↦ (x.1, x.2 * h)) fun _ _ ↦
    levelSetoid_mul_right fun u hu ↦ Subgroup.mem_map.2 ⟨u, hu, by simp⟩
  invFun := Quotient.map (fun x ↦ (x.1, x.2 * h⁻¹)) fun _ _ ↦
    levelSetoid_mul_right <| by
      rintro _ ⟨u, hu, rfl⟩
      simpa [mul_assoc] using hu
  left_inv := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (Prod.ext rfl (mul_inv_cancel_right _ _))
  right_inv := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (Prod.ext rfl (inv_mul_cancel_right _ _))
  continuous_toFun := (continuous_quotient_mk'.comp
    (continuous_fst.prodMk (continuous_snd.mul continuous_const))).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp
    (continuous_fst.prodMk (continuous_snd.mul continuous_const))).quotient_lift _

/-- Right translation by `h` sends the class of `(z, a)` to the class of `(z, ah)`. -/
@[simp]
theorem translate_mk (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (x : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    translate U h (Quotient.mk _ x) = Quotient.mk _ (x.1, x.2 * h) :=
  (rfl)

/-- The inverse of right translation by `h` sends the class of `(z, a)` to the class of
`(z, ah⁻¹)`. -/
@[simp]
theorem translate_symm_mk (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (x : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (translate U h).symm (Quotient.mk _ x) = Quotient.mk _ (x.1, x.2 * h⁻¹) :=
  (rfl)

/-- Right translation by `h ∈ U` is the identity of `X_U`, up to the equality `h⁻¹Uh = U`. -/
theorem levelMap_translate_of_mem {h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hh : h ∈ U)
    (hU : U.map (MulAut.conj h⁻¹ : _ →* _) ≤ U) (x : LevelSpace U) :
    levelMap hU (translate U h x) = x := by
  induction x using Quotient.inductionOn with | _ x
  rw [translate_mk, levelMap_mk]
  refine Quotient.sound ((levelSetoid U).symm ?_)
  exact (levelSetoid_def U).2 ⟨1, one_mem _, h, hh, by simp, by simp⟩

/-- Right translation by `h` followed by right translation by `k` is right translation by `hk`, up
to the equality `k⁻¹(h⁻¹Uh)k = (hk)⁻¹U(hk)`. -/
theorem levelMap_translate_translate (h k : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hU : (U.map (MulAut.conj h⁻¹ : GL (Fin 2) (FiniteAdeleRing ℤ ℚ) →* _)).map
        (MulAut.conj k⁻¹ : GL (Fin 2) (FiniteAdeleRing ℤ ℚ) →* _) ≤
      U.map (MulAut.conj (h * k)⁻¹ : GL (Fin 2) (FiniteAdeleRing ℤ ℚ) →* _)) (x : LevelSpace U) :
    levelMap hU (translate _ k (translate U h x)) = translate U (h * k) x := by
  induction x using Quotient.inductionOn with | _ x
  simp [mul_assoc]

/-- **Right translation commutes with change of level.** -/
theorem levelMap_translate (hU : U' ≤ U) (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (x : LevelSpace U') :
    levelMap (Subgroup.map_mono hU) (translate U' h x) = translate U h (levelMap hU x) := by
  induction x using Quotient.inductionOn with | _ x
  simp

/-- Right translation by `h` sends the point of the component of `g` represented by `z` to the point
of the component of `gh` represented by `z`. -/
theorem translate_componentMap (g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (z : ℍ) :
    translate U h (componentMap U g (Quotient.mk _ z)) =
      componentMap (U.map (MulAut.conj h⁻¹ : _ →* _)) (g * h) (Quotient.mk _ z) := by
  simp

end AdelicExamples.GL2

end TauCeti
