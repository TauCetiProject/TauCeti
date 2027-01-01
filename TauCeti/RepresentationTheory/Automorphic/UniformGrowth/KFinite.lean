/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.RepresentationTheory.Automorphic.Comap
public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.KFinite
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.ConstantTerm
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Comap
import TauCeti.RepresentationTheory.GFinite.Conjugate

/-!
# Compact-finite functions of uniform moderate growth

Let `G` be the archimedean group, `D` the group of finite adelic points, `H` a height on `G × D`,
`Γ` a subgroup of `G × D` and `K` a subgroup of `G`, such as a maximal compact subgroup. This file
studies the smooth functions of finite level on `G × D` which are left invariant under `Γ`, right
`K`-finite and of uniform moderate growth: one exponent `N` bounds all derivatives `R(u) f` by
multiples of `H ^ N`. No finiteness under the centre of the enveloping algebra is imposed; the
functions which satisfy it are the automorphic forms, if `K` is the maximal compact subgroup of a
Cartan decomposition of `G`.

## Main definitions

* `TauCeti.adelicSmoothFunctions.kFiniteUniformModerateGrowth I H Γ K`: the space of functions.
* `TauCeti.adelicSmoothFunctions.kFiniteUniformModerateGrowthSubrepresentation`: the action on it
  of the normalizer of `K` and of `D`, which is smooth for `D`.

## Main results

* `TauCeti.adelicSmoothFunctions.representation_mem_kFiniteUniformModerateGrowth`: stability under
  the enveloping algebra.
* `TauCeti.adelicSmoothFunctions.map_rightTranslate_kFiniteUniformModerateGrowth`: right translation
  by `y` carries the space for `K` onto the space for the conjugate `y.1 K y.1⁻¹`.
* `TauCeti.adelicSmoothFunctions.comap_mem_kFiniteUniformModerateGrowth`: pullback along
  homomorphisms.
* `TauCeti.adelicSmoothFunctions.constantTerm_mem_kFiniteUniformModerateGrowth`: constant terms.
* `TauCeti.adelicSmoothFunctions.automorphicForms_le_kFiniteUniformModerateGrowth`,
  `adelicSmoothFunctions.isAutomorphicForm_iff_mem_kFiniteUniformModerateGrowth_and_isCenterFinite`:
  the automorphic forms are the functions in this space finite under the centre.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2–4.3.
* J. Franke, *Harmonic analysis in weighted `L₂`-spaces*, Ann. Sci. École Norm. Sup. (4) 31
  (1998), §2.3, p. 198.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H H' : G × D → ℝ} {Γ : Subgroup (G × D)} {K : Subgroup G} {f : adelicSmoothFunctions I G D}

variable (I H Γ K) in
/-- The left `Γ`-invariant smooth functions of finite level which are right `K`-finite and of
uniform moderate growth for `H`. -/
def kFiniteUniformModerateGrowth : Submodule ℂ (adelicSmoothFunctions I G D) :=
  (kFiniteFunctions I D K.subtype).toSubmodule ⊓ uniformModerateGrowth I H Γ

variable (I H Γ K) in
theorem kFiniteUniformModerateGrowth_def :
    kFiniteUniformModerateGrowth I H Γ K =
      (kFiniteFunctions I D K.subtype).toSubmodule ⊓ uniformModerateGrowth I H Γ :=
  (rfl)

/-- Membership is `K`-finiteness together with uniform moderate growth. -/
theorem mem_kFiniteUniformModerateGrowth :
    f ∈ kFiniteUniformModerateGrowth I H Γ K ↔
      Representation.IsGFinite
        ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp K.subtype)) f ∧
      f ∈ uniformModerateGrowth I H Γ := by
  rw [kFiniteUniformModerateGrowth_def, Submodule.mem_inf, LieSubmodule.mem_toSubmodule,
    mem_kFiniteFunctions]

/-- Heights of moderate growth in each other define the same space. -/
theorem kFiniteUniformModerateGrowth_congr (hH : ∀ x, 1 ≤ H x) (hH' : ∀ x, 1 ≤ H' x)
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    kFiniteUniformModerateGrowth I H Γ K = kFiniteUniformModerateGrowth I H' Γ K := by
  rw [kFiniteUniformModerateGrowth_def, kFiniteUniformModerateGrowth_def,
    uniformModerateGrowth_congr hH hH' h h']

/-- The space is stable under the enveloping algebra. -/
theorem representation_mem_kFiniteUniformModerateGrowth
    (hf : f ∈ kFiniteUniformModerateGrowth I H Γ K)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈
      kFiniteUniformModerateGrowth I H Γ K :=
  Submodule.mem_inf.2 ⟨representation_apply_mem_lieSubmodule _ _ _ (Submodule.mem_inf.1 hf).1 u,
    representation_mem_uniformModerateGrowth (Submodule.mem_inf.1 hf).2 u⟩

/-- The constant functions have uniform moderate growth and are `K`-finite. -/
@[simp]
theorem algebraMap_mem_kFiniteUniformModerateGrowth (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ kFiniteUniformModerateGrowth I H Γ K := by
  refine mem_kFiniteUniformModerateGrowth.2 ⟨?_, algebraMap_mem_uniformModerateGrowth c⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (IsAutomorphicForm.one (Γ := Γ) (height := H)).compactFinite.smul c

/-! ### Right translation -/

/-- If the translate of the height by `y` has moderate growth in the height, right translation by
`y` takes the functions for `K` to functions for the conjugate `y.1 K y.1⁻¹`. -/
theorem rightTranslate_mem_kFiniteUniformModerateGrowth (hH : ∀ x, 1 ≤ H x) (y : G × D)
    (hy : HasModerateGrowth H fun x ↦ H (x * y)) (hf : f ∈ kFiniteUniformModerateGrowth I H Γ K) :
    rightTranslate I G D y f ∈ kFiniteUniformModerateGrowth I H Γ (MulAut.conj y.1 • K) := by
  obtain ⟨hK, hf⟩ := mem_kFiniteUniformModerateGrowth.1 hf
  refine mem_kFiniteUniformModerateGrowth.2
    ⟨?_, rightTranslate_mem_uniformModerateGrowth hH y hy hf⟩
  exact hK.apply_of_mul_eq (Subgroup.equivSMul (MulAut.conj y.1) K).symm fun u ↦ by
    ext <;> simp [Subgroup.equivSMul_conj_symm_apply_coe, mul_assoc]

/-- If the translates of the height by `y` and `y⁻¹` have moderate growth in the height, right
translation by `y` carries the functions for `K` onto those for the conjugate `y.1 K y.1⁻¹`. -/
theorem map_rightTranslate_kFiniteUniformModerateGrowth (hH : ∀ x, 1 ≤ H x) {y : G × D}
    (hy : HasModerateGrowth H fun x ↦ H (x * y)) (hy' : HasModerateGrowth H fun x ↦ H (x * y⁻¹)) :
    (kFiniteUniformModerateGrowth I H Γ K).map (rightTranslate I G D y) =
      kFiniteUniformModerateGrowth I H Γ (MulAut.conj y.1 • K) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf ↦
    rightTranslate_mem_kFiniteUniformModerateGrowth hH y hy hf) fun f hf ↦
      ⟨rightTranslate I G D y⁻¹ f, ?_, (rightTranslate I G D).self_inv_apply y f⟩
  simpa only [SetLike.mem_coe, Prod.fst_inv, map_inv, inv_smul_smul] using
    rightTranslate_mem_kFiniteUniformModerateGrowth hH y⁻¹ hy' hf

variable (I Γ K) in
/-- **Right translation on the space of `K`-finite functions of uniform moderate growth.** If the
right translates of the height by the normalizer of `K` in `G` and by `D` have moderate growth in
the height, both groups act on the space. -/
def kFiniteUniformModerateGrowthSubrepresentation (hH : ∀ x, 1 ≤ H x)
    (hy : ∀ y : Subgroup.normalizer (K : Set G) × D,
      HasModerateGrowth H fun x ↦ H (x * (y.1.val, y.2))) :
    Subrepresentation ((rightTranslate I G D).comp
      ((Subgroup.normalizer (K : Set G)).subtype.prodMap (MonoidHom.id D))) where
  toSubmodule := kFiniteUniformModerateGrowth I H Γ K
  apply_mem_toSubmodule y f hf := by
    have hK : MulAut.conj y.1.val • K = K := by
      rw [← map_conj_eq_conj_smul, Subgroup.mem_normalizer_iff_map_conj_eq.mp y.1.property]
    simpa only [hK, MonoidHom.comp_apply, MonoidHom.coe_prodMap, Prod.map_apply',
      Subgroup.subtype_apply, MonoidHom.id_apply] using
      rightTranslate_mem_kFiniteUniformModerateGrowth hH (y.1.val, y.2) (hy y) hf

variable {hH : ∀ x, 1 ≤ H x} {hy : ∀ y : Subgroup.normalizer (K : Set G) × D,
  HasModerateGrowth H fun x ↦ H (x * (y.1.val, y.2))}

@[simp]
theorem kFiniteUniformModerateGrowthSubrepresentation_toSubmodule :
    (kFiniteUniformModerateGrowthSubrepresentation I Γ K hH hy).toSubmodule =
      kFiniteUniformModerateGrowth I H Γ K :=
  (rfl)

@[simp]
theorem mem_kFiniteUniformModerateGrowthSubrepresentation :
    f ∈ kFiniteUniformModerateGrowthSubrepresentation I Γ K hH hy ↔
      f ∈ kFiniteUniformModerateGrowth I H Γ K := by
  rw [← Subrepresentation.mem_toSubmodule,
    kFiniteUniformModerateGrowthSubrepresentation_toSubmodule]

/-- The action of `D` on the space is smooth: every function has an open level. -/
instance isSmooth_kFiniteUniformModerateGrowthSubrepresentation [SeparatelyContinuousMul D] :
    Representation.IsSmooth
      ((kFiniteUniformModerateGrowthSubrepresentation I Γ K hH hy).toRepresentation.comp
        (MonoidHom.inr (Subgroup.normalizer (K : Set G)) D)) :=
  isSmooth_toRepresentation_comp_inr _

/-! ### Automorphic forms -/

/-- A `K`-finite function of uniform moderate growth which is finite under the centre of the
enveloping algebra is an automorphic form. -/
theorem isAutomorphicForm_of_mem_kFiniteUniformModerateGrowth (hH : ∀ x, 1 ≤ H x)
    (hf : f ∈ kFiniteUniformModerateGrowth I H Γ K)
    (hZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) : IsAutomorphicForm Γ K H f := by
  obtain ⟨hK, hf⟩ := mem_kFiniteUniformModerateGrowth.1 hf
  exact ⟨uniformModerateGrowth_le_leftInvariant hf, hK, hZ, by
    simpa using hasModerateGrowth_representation_of_mem_uniformModerateGrowth hH hf 1⟩

section Cartan

variable {H : GroupHeight (G × D)} (C : Lie.ReductiveCartanDatum I G)

/-- **Automorphic forms have uniform moderate growth**, if `K` is the maximal compact subgroup of a
Cartan decomposition of `G`. -/
theorem automorphicForms_le_kFiniteUniformModerateGrowth :
    automorphicForms I Γ C.fixedSubgroup H.one_le ≤
      kFiniteUniformModerateGrowth I H Γ C.fixedSubgroup := fun _ hf ↦
  mem_kFiniteUniformModerateGrowth.2 ⟨(mem_automorphicForms.1 hf).compactFinite,
    (mem_smoothAutomorphicForms.1 (automorphicForms_le_smoothAutomorphicForms C hf)).1⟩

/-- **Automorphic forms are the `K`-finite functions of uniform moderate growth which are finite
under the centre** of the enveloping algebra, if `K` is the maximal compact subgroup of a Cartan
decomposition of `G`. -/
theorem isAutomorphicForm_iff_mem_kFiniteUniformModerateGrowth_and_isCenterFinite :
    IsAutomorphicForm Γ C.fixedSubgroup H f ↔
      f ∈ kFiniteUniformModerateGrowth I H Γ C.fixedSubgroup ∧
        IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f :=
  ⟨fun hf ↦ ⟨automorphicForms_le_kFiniteUniformModerateGrowth C (mem_automorphicForms.2 hf),
    hf.centerFinite⟩, fun hf ↦ isAutomorphicForm_of_mem_kFiniteUniformModerateGrowth H.one_le
      hf.1 hf.2⟩

end Cartan

/-! ### Pullback -/

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] {I' : ModelWithCorners ℝ E' M'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace M' P] [Group P] [LieGroup I' ∞ P]
  {D' : Type*} [Group D'] [TopologicalSpace D'] [ContinuousConstSMul (ConjAct D') D']
  {φ : ContMDiffMonoidMorphism I' I ∞ P G} {ψ : D' →ₜ* D} {HP : P × D' → ℝ}
  {Γ' : Subgroup (P × D')} {K' : Subgroup P}

/-- **Pullback preserves uniform moderate growth and compact-finiteness**, if `φ` maps `K'` into
`K`, `φ × ψ` maps `Γ'` into `Γ`, and the height on `G × D` pulls back to a function of moderate
growth in the height on `P × D'`. -/
theorem comap_mem_kFiniteUniformModerateGrowth (hH : ∀ x, 1 ≤ H x)
    (h : HasModerateGrowth HP fun x ↦ H (φ x.1, ψ x.2)) (hK : K'.map φ.toMonoidHom ≤ K)
    (hΓ : Γ' ≤ Γ.comap (φ.toMonoidHom.prodMap ψ.toMonoidHom))
    (hf : f ∈ kFiniteUniformModerateGrowth I H Γ K) :
    comap φ ψ f ∈ kFiniteUniformModerateGrowth I' HP Γ' K' := by
  obtain ⟨hfK, hf⟩ := mem_kFiniteUniformModerateGrowth.1 hf
  refine mem_kFiniteUniformModerateGrowth.2
    ⟨?_, comap_mem_uniformModerateGrowth hH h hΓ hf⟩
  let ι : K' →* K := (φ.toMonoidHom.comp K'.subtype).codRestrict _ fun k ↦
    hK (Subgroup.mem_map_of_mem _ k.property)
  have hι (k) : ((ι k : G), (1 : D)) = (φ k.val, ψ 1) := Prod.ext (by simp [ι]) (map_one _).symm
  refine (hfK.comp ι).map <|
    (comap φ ψ).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun k g ↦ ?_
  simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, Subgroup.subtype_apply, hι,
    AlgHom.toLinearMap_apply]
  exact comap_rightTranslate φ ψ (k.val, 1) g

end Comap

/-! ### Constant terms -/

/-- **The constant term preserves uniform moderate growth and compact-finiteness.** -/
theorem constantTerm_mem_kFiniteUniformModerateGrowth [IsTopologicalGroup G] [IsTopologicalGroup D]
    {H : GroupHeight (G × D)} {N : Subgroup (G × D)} [LocallyCompactSpace N]
    [SecondCountableTopology N] [T2Space N] [DiscreteTopology (Γ.subgroupOf N)]
    [CompactSpace (N ⧸ Γ.subgroupOf N)] {f : leftInvariant I Γ}
    (hf : f.val ∈ kFiniteUniformModerateGrowth I H Γ K) :
    constantTerm I Γ N f ∈
      kFiniteUniformModerateGrowth I H (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) K := by
  rw [mem_kFiniteUniformModerateGrowth] at hf ⊢
  exact ⟨isGFinite_constantTerm _ hf.1, constantTerm_mem_uniformModerateGrowth hf.2⟩

end TauCeti.adelicSmoothFunctions
