/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Arithmetic
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Components
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Homeomorph.Quotient

/-!
# The adelic quotient for `GL₂` over `ℚ` as a union of quotients of the upper half-plane

For a subgroup `U` of `GL₂(𝔸_f)`, the level space of `U` is the quotient
`X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)` (`TauCeti.AdelicExamples.GL2.LevelSpace`): the pairs `(z, a)` up
to `(z, a) ∼ (q z, q a u)` for `q ∈ GL₂(ℚ)^+` and `u ∈ U`. It is a model of
`GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U`. For open `U` it is the disjoint union of quotients of the upper
half-plane: if `g_c` represents the double coset `c ∈ GL₂(ℚ)^+\GL₂(𝔸_f)/U`, then
`[z] ↦ [(z, g_c)]` is a homeomorphism

`⊔_c Γ_{g_c,U}\ℍ ≃ X_U`,  `Γ_{g,U} = GL₂(ℚ)^+ ∩ gUg⁻¹`.

If moreover `det U` contains the everywhere-integral units, there is one component, and `X_U` is
`Γ_{g,U}\ℍ` for any `g`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.LevelSpace U`: the quotient `GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)`.
* `TauCeti.AdelicExamples.GL2.componentMap U g`: the map `Γ_{g,U}\ℍ → X_U`, `[z] ↦ [(z, g)]`.
* `TauCeti.AdelicExamples.GL2.componentHomeomorph`: the homeomorphism `⊔_c Γ_{g_c,U}\ℍ ≃ X_U`.
* `TauCeti.AdelicExamples.GL2.levelSpaceHomeomorph`: the homeomorphism `Γ_{g,U}\ℍ ≃ X_U` when
  `det U` contains the everywhere-integral units.
* `TauCeti.AdelicExamples.GL2.quotientComponentHomeomorph`: the homeomorphism `Γ\ℍ ≃ Γ_{g,U}\ℍ`
  when `Γ_{g,U}` is the image of a subgroup `Γ` of `SL₂(ℤ)`.

## Main results

* `TauCeti.AdelicExamples.GL2.isOpenQuotientMap_mk_levelSetoid`: the projection
  `ℍ × GL₂(𝔸_f) → X_U` is an open quotient map.
* `TauCeti.AdelicExamples.GL2.isOpenEmbedding_componentMap`: each component is an open subspace.
* `TauCeti.AdelicExamples.GL2.exists_componentHomeomorph`: the homeomorphism `⊔_c Γ_{g_c,U}\ℍ ≃ X_U`
  in existential form, with the groups `Γ_{g_c,U}` given up to equality.
* `TauCeti.AdelicExamples.GL2.t2Space_levelSpace`: for compact open `U`, `X_U` is Hausdorff.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction Topology
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

variable (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))

/-- The equivalence relation `(z, a) ∼ (q z, q a u)`, for `q ∈ GL₂(ℚ)^+` and `u ∈ U`, on
`ℍ × GL₂(𝔸_f)`. -/
def levelSetoid : Setoid (ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) where
  r x y := ∃ q ∈ GLPos (Fin 2) ℚ, ∃ u ∈ U,
    y.1 = GeneralLinearGroup.map (algebraMap ℚ ℝ) q • x.1 ∧
      y.2 = GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * x.2 * u
  iseqv :=
    { refl x := ⟨1, one_mem _, 1, one_mem _, by simp, by simp⟩
      symm := by
        rintro x y ⟨q, hq, u, hu, h₁, h₂⟩
        exact ⟨q⁻¹, inv_mem hq, u⁻¹, inv_mem hu, by simp [h₁], by simp [h₂, mul_assoc]⟩
      trans := by
        rintro x y z ⟨q, hq, u, hu, h₁, h₂⟩ ⟨q', hq', u', hu', h₁', h₂'⟩
        exact ⟨q' * q, mul_mem hq' hq, u * u', mul_mem hu hu', by simp [h₁, h₁', mul_smul],
          by simp [h₂, h₂', mul_assoc]⟩ }

/-- The relation defining the level space. -/
theorem levelSetoid_def {x y : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    levelSetoid U x y ↔ ∃ q ∈ GLPos (Fin 2) ℚ, ∃ u ∈ U,
      y.1 = GeneralLinearGroup.map (algebraMap ℚ ℝ) q • x.1 ∧
        y.2 = GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * x.2 * u :=
  .rfl

/-- **The level space** `X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)` with the quotient topology, a model of
`GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U`. -/
abbrev LevelSpace : Type := Quotient (levelSetoid U)

/-- The class of `(z, a u)` is that of `(z, a)` for `u ∈ U`. -/
theorem mk_mul_right_of_mem (z : ℍ) (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) :
    Quotient.mk (levelSetoid U) (z, a * u) = Quotient.mk (levelSetoid U) (z, a) :=
  (Quotient.sound ((levelSetoid_def U).2 ⟨1, one_mem _, u, hu, by simp, by simp⟩)).symm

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

/-- The map `Γ_{g,U}\ℍ → X_U` sending the orbit of `z` to the class of `(z, g)`. -/
def componentMap (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    orbitRel.Quotient (componentGroupReal U g) ℍ → LevelSpace U :=
  Quotient.lift (fun z ↦ Quotient.mk (levelSetoid U) (z, g)) <| by
    rintro z w ⟨⟨_, hγ'⟩, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_componentGroupReal_iff.1 hγ'
    obtain ⟨hpos, hγU⟩ := mem_componentGroup_iff.1 hγ
    refine Quotient.sound ((levelSetoid U).symm ?_)
    exact (levelSetoid_def U).2 ⟨γ, hpos, _, inv_mem hγU, rfl, by simp [mul_assoc]⟩

/-- `componentMap U g` sends the orbit of `z` to the class of `(z, g)`. -/
@[simp]
theorem componentMap_mk (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (z : ℍ) :
    componentMap U g (Quotient.mk _ z) = Quotient.mk (levelSetoid U) (z, g) :=
  (rfl)

/-- `componentMap U g` is continuous. -/
@[fun_prop]
theorem continuous_componentMap (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    Continuous (componentMap U g) :=
  (continuous_quotient_mk'.comp (.prodMk_left g)).quotient_lift _

/-- Classes of `(z, g)` and `(w, h)` in the level space agree only when `g` and `h` lie in the same
double coset. -/
theorem mk_eq_mk_of_componentMap_eq {g h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    {x : orbitRel.Quotient (componentGroupReal U g) ℍ}
    {y : orbitRel.Quotient (componentGroupReal U h) ℍ}
    (hxy : componentMap U g x = componentMap U h y) :
    DoubleCoset.mk glPosRat U g = DoubleCoset.mk glPosRat U h := by
  induction x using Quotient.inductionOn with | _ z
  induction y using Quotient.inductionOn with | _ w
  obtain ⟨q, hq, u, hu, -, h₂⟩ := (levelSetoid_def U).1 (Quotient.exact hxy)
  exact DoubleCoset.eq.2 ⟨_, mem_glPosRat_iff.2 ⟨q, hq, rfl⟩, u, hu, h₂⟩

/-- `componentMap U g` is injective. -/
theorem componentMap_injective (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    Function.Injective (componentMap U g) := by
  rintro ⟨z⟩ ⟨w⟩ hzw
  obtain ⟨q, hq, u, hu, h₁, h₂⟩ := (levelSetoid_def U).1 (Quotient.exact hzw.symm)
  refine Quotient.sound ⟨⟨GeneralLinearGroup.map (algebraMap ℚ ℝ) q,
    map_mem_componentGroupReal_iff.2 (mem_componentGroup_iff.2 ⟨hq, ?_⟩)⟩, h₁.symm⟩
  have : g⁻¹ * GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * g = u⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, mul_assoc, mul_assoc, inv_mul_eq_one, ← mul_assoc]
    exact h₂
  exact this ▸ inv_mem hu

/-- The class of `(z, a)` lies in the image of `componentMap U g` when `a` and `g` lie in the same
double coset. -/
theorem mk_mem_range_componentMap {g a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (h : DoubleCoset.mk glPosRat U g = DoubleCoset.mk glPosRat U a) (z : ℍ) :
    Quotient.mk (levelSetoid U) (z, a) ∈ Set.range (componentMap U g) := by
  obtain ⟨_, hq', u, hu, ha⟩ := DoubleCoset.eq.1 h
  obtain ⟨q, hq, rfl⟩ := mem_glPosRat_iff.1 hq'
  refine ⟨Quotient.mk _ ((GeneralLinearGroup.map (algebraMap ℚ ℝ) q)⁻¹ • z), Quotient.sound ?_⟩
  exact (levelSetoid_def U).2 ⟨q, hq, u, hu, by simp, ha⟩

variable {U}

/-- For open `U`, `componentMap U g` is an open map: the image of `W` is the image in `X_U` of the
open set `V × gU`, where `V` is the preimage of `W` in `ℍ`. -/
theorem isOpenMap_componentMap (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : IsOpenMap (componentMap U g) := by
  intro W hW
  have key : componentMap U g '' W = Quotient.mk (levelSetoid U) ''
      ((Quotient.mk _ ⁻¹' W) ×ˢ ((g * ·) '' (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      induction y using Quotient.inductionOn with | _ z
      exact ⟨(z, g * 1), ⟨hy, 1, one_mem U, rfl⟩, mk_mul_right_of_mem U z g (one_mem U)⟩
    · rintro ⟨⟨z, _⟩, ⟨hz, u, hu, rfl⟩, rfl⟩
      exact ⟨Quotient.mk _ z, hz, (mk_mul_right_of_mem U z g hu).symm⟩
  rw [key]
  exact (isOpenQuotientMap_mk_levelSetoid U).isOpenMap _
    ((hW.preimage continuous_quotient_mk').prod (isOpenMap_mul_left g _ hU))

/-- **Each component is an open subspace of the level space**: for open `U`, `[z] ↦ [(z, g)]` is an
open embedding `Γ_{g,U}\ℍ → X_U`. -/
theorem isOpenEmbedding_componentMap
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : IsOpenEmbedding (componentMap U g) :=
  .of_continuous_injective_isOpenMap (continuous_componentMap U g) (componentMap_injective U g)
    (isOpenMap_componentMap hU g)

/-- **The adelic quotient as a disjoint union of quotients of the upper half-plane.** For an open
subgroup `U` of `GL₂(𝔸_f)` and representatives `rep c` of the double cosets
`c ∈ GL₂(ℚ)^+\GL₂(𝔸_f)/U`, the map `[z] ↦ [(z, rep c)]` is a homeomorphism from the disjoint union
of the quotients `Γ_{rep c,U}\ℍ` onto the level space `X_U`. -/
def componentHomeomorph (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) :
    (Σ c : Components U, orbitRel.Quotient (componentGroupReal U (rep c)) ℍ) ≃ₜ LevelSpace U :=
  Equiv.toHomeomorphOfContinuousOpen
    (.ofBijective (fun x ↦ componentMap U (rep x.1) x.2) <| by
      constructor
      · rintro ⟨c, x⟩ ⟨d, y⟩ hxy
        obtain rfl : c = d := by
          rw [← hrep c, ← hrep d]
          exact mk_eq_mk_of_componentMap_eq U hxy
        exact congrArg _ (componentMap_injective U _ hxy)
      · rintro ⟨z, a⟩
        obtain ⟨x, hx⟩ := mk_mem_range_componentMap U (hrep (DoubleCoset.mk glPosRat U a)) z
        exact ⟨⟨_, x⟩, hx⟩)
    (continuous_sigma fun c ↦ continuous_componentMap U (rep c))
    (isOpenMap_sigma.2 fun c ↦ isOpenMap_componentMap hU (rep c))

/-- `componentHomeomorph` sends the orbit of `z` in the component `c` to the class of
`(z, rep c)`. -/
@[simp]
theorem componentHomeomorph_mk (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) (c : Components U) (z : ℍ) :
    componentHomeomorph hU rep hrep ⟨c, Quotient.mk _ z⟩ =
      Quotient.mk (levelSetoid U) (z, rep c) :=
  (rfl)

/-- **The upper half-plane decomposition**, in existential form: for open `U` and representatives
`rep c` of the double cosets, `[z] ↦ [(z, rep c)]` is a homeomorphism `⊔_c H c\ℍ ≃ X_U`, for any
subgroups `H c` equal to the congruence groups `Γ_{rep c,U}`. -/
theorem exists_componentHomeomorph
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (rep : Components U → GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hrep : ∀ c, DoubleCoset.mk glPosRat U (rep c) = c) {H : Components U → Subgroup (GL (Fin 2) ℝ)}
    (hH : ∀ c, componentGroupReal U (rep c) = H c) :
    ∃ e : (Σ c : Components U, orbitRel.Quotient (H c) ℍ) ≃ₜ LevelSpace U,
      ∀ (c : Components U) (z : ℍ),
        e ⟨c, Quotient.mk _ z⟩ = Quotient.mk (levelSetoid U) (z, rep c) := by
  obtain rfl : (fun c ↦ componentGroupReal U (rep c)) = H := funext hH
  exact ⟨componentHomeomorph hU rep hrep, fun c z ↦ componentHomeomorph_mk hU rep hrep c z⟩

/-- **A connected level space.** If `U` is open and `det U` contains the everywhere-integral units,
then `[z] ↦ [(z, g)]` is a homeomorphism `Γ_{g,U}\ℍ ≃ X_U` for every `g ∈ GL₂(𝔸_f)`. -/
def levelSpaceHomeomorph (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    orbitRel.Quotient (componentGroupReal U g) ℍ ≃ₜ LevelSpace U :=
  (isOpenEmbedding_componentMap hU g).toHomeomorphOfSurjective <| by
    have := subsingleton_components hU hdet
    rintro ⟨z, a⟩
    exact mk_mem_range_componentMap U (Subsingleton.elim _ _) z

/-- `levelSpaceHomeomorph` sends the orbit of `z` to the class of `(z, g)`. -/
@[simp]
theorem levelSpaceHomeomorph_mk (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (z : ℍ) :
    levelSpaceHomeomorph hU hdet g (Quotient.mk _ z) = Quotient.mk (levelSetoid U) (z, g) :=
  (rfl)

/-- `levelSpaceHomeomorph` is the component map. -/
theorem levelSpaceHomeomorph_apply (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ U.map GeneralLinearGroup.det)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (x : orbitRel.Quotient (componentGroupReal U g) ℍ) :
    levelSpaceHomeomorph hU hdet g x = componentMap U g x :=
  (rfl)

/-- If the component group `Γ_{g,U}` is the image of the subgroup `Γ` of `SL₂(ℤ)`, then `Γ\ℍ` is
the component `Γ_{g,U}\ℍ`. -/
def quotientComponentHomeomorph {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {Γ : Subgroup SL(2, ℤ)}
    (h : componentGroupReal U g = Γ.map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) :
    orbitRel.Quotient Γ ℍ ≃ₜ orbitRel.Quotient (componentGroupReal U g) ℍ :=
  (Γ.orbitRelQuotientHomeomorphMap SpecialLinearGroup.mapGL_smul).trans <|
    Homeomorph.Quotient.congrRight fun _ _ ↦ by rw [h]

/-- `quotientComponentHomeomorph` sends the orbit of `z` to the orbit of `z`. -/
@[simp]
theorem quotientComponentHomeomorph_mk {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    {Γ : Subgroup SL(2, ℤ)}
    (h : componentGroupReal U g = Γ.map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ))
    (z : ℍ) : quotientComponentHomeomorph h (Quotient.mk _ z) = Quotient.mk _ z := by
  rw [quotientComponentHomeomorph, Homeomorph.trans_apply,
    Subgroup.orbitRelQuotientHomeomorphMap_mk, Homeomorph.Quotient.congrRight_mk]

/-- For compact open `U`, the level space is Hausdorff. -/
theorem t2Space_levelSpace (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) : T2Space (LevelSpace U) := by
  have (c : Components U) :
      T2Space (orbitRel.Quotient (componentGroupReal U (Quotient.out c)) ℍ) :=
    t2Space_quotient_componentGroupReal hU' hU
  exact (componentHomeomorph hU Quotient.out DoubleCoset.out_eq').t2Space

end AdelicExamples.GL2

end TauCeti
