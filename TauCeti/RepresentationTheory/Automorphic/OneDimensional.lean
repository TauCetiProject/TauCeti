/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CharacterTwist
public import TauCeti.RepresentationTheory.Automorphic.FiniteDimensional
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.Automorphic.KFinite
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# One-dimensional representations in spaces of adelic functions

Let `G` be the archimedean group and `D` the group of finite adelic points. A character `χ` of
`G × D` that is smooth of finite level is itself a function on `G × D`. The complexified Lie algebra
`𝔤` of `G` acts on it by right differentiation through the differential of `χ`, and `K` and `D` act
by right translation through the restrictions of `χ`. So the line spanned by `χ` is a
one-dimensional joint module for `𝔤`, `K` and `D`.

Conversely, suppose that `K` meets every connected component of `G`, as a maximal compact subgroup
does. Let `f` be a nonzero function on which `𝔤`, `K` and `D` act through characters. The action of
`𝔤` integrates to the one-parameter subgroups, so `G × D` acts on the line of `f` by right
translation, and `f` is a multiple of a character. Hence a space of functions contains a
one-dimensional module at most once as a submodule, and it does so exactly when the space contains
the character.

For commutative groups with locally finite actions, as for the automorphic forms on a torus, these
one-dimensional modules are all the irreducible admissible subquotients. For `GL₁` over a number
field, the characters are Hecke characters.

The space of functions is given by an injective map `r` from a joint module to the smooth functions
of finite level that carries the three actions to right differentiation, right translation by `K`
and right translation by `D`. No growth condition is used.

## Main definitions

* `TauCeti.adelicSmoothFunctions.eigenfunctions`: the functions on which `𝔤`, `K` and `D` act
  through given characters.

## Main results

* `TauCeti.adelicSmoothFunctions.exists_smoothCharacter_of_mem_eigenfunctions`: a nonzero joint
  eigenfunction is a multiple of a smooth character.
* `TauCeti.adelicSmoothFunctions.isGFinite_of_mem_leftInvariant`: for commutative groups, finiteness
  under the centre and left invariance under a large enough subgroup imply finiteness under `D`.
* `TauCeti.adelicSmoothFunctions.isGFinite_rightTranslate_of_isCenterFinite`: for a single function
  that is also finite under `K`, they imply finiteness under all of `G × D`.
* `TauCeti.adelicSmoothFunctions.isIrreducibleAdmissibleSubquotientOf_ofCharacter`,
  `TauCeti.adelicSmoothFunctions.multiplicity_ofCharacter_eq_one`: a smooth character in a space of
  functions defines an irreducible admissible subquotient, of multiplicity one.
* `TauCeti.adelicSmoothFunctions.mem_jointInvariants_iff_exists_algebraMap_eq`: the joint invariants
  of a space of functions are the constant functions in it.
* `isIrreducibleAdmissibleSubquotientOf_of_isTrivial` and `multiplicity_eq_one_of_isTrivial`, in the
  namespace `TauCeti.adelicSmoothFunctions`: the trivial representation in a space of functions that
  contains the constants.
* `isIrreducibleAdmissibleSubquotientOf_iff_existsUnique_smoothCharacter`, in the namespace
  `TauCeti.adelicSmoothFunctions`: for commutative groups, every irreducible admissible subquotient
  is of this form, for a unique character.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2 and 4.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold LieAlgebra

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D]
  [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing
attribute [local instance] instLieGroupOne ContMDiffMul.boundarylessManifold

variable {K : Type*} [ContinuousConstSMul (ConjAct D) D]

section Monoid

variable [Monoid K]

/-! ### Joint eigenfunctions -/

variable (j : K →* G) (ψ : GKModule.PairCharacter ((Lie.complexAd I G).comp j)) (η : D →* ℂˣ)

/-- The smooth functions of finite level on which `𝔤` and `K` act through the character `ψ` of the
pair, by right differentiation and right translation, and `D` acts by right translation through
`η`. This is the joint eigenspace `TauCeti.GKModule.jointEigenspace` of these actions. -/
def eigenfunctions : Submodule ℂ (adelicSmoothFunctions I G D) :=
  GKModule.jointEigenspace ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp j))
    (finiteRightTranslate I G D) ψ η

theorem eigenfunctions_def : eigenfunctions j ψ η =
    GKModule.jointEigenspace ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp j))
      (finiteRightTranslate I G D) ψ η :=
  (rfl)

variable {j ψ η}

@[simp]
theorem mem_eigenfunctions {f : adelicSmoothFunctions I G D} : f ∈ eigenfunctions j ψ η ↔
    (∀ X, derivedAction I G D X f = ψ.toLieCharacter X • f) ∧
      (∀ a, rightTranslate I G D (j a, 1) f = (ψ.toMonoidHom a : ℂ) • f) ∧
        ∀ t, finiteRightTranslate I G D t f = (η t : ℂ) • f := by
  simp [eigenfunctions_def, lie_eq_derivedAction]

/-- A smooth character is an eigenfunction for its archimedean and finite parts. -/
theorem characterUnit_mem_eigenfunctions (χ : smoothCharacters I G D) :
    (characterUnit χ : adelicSmoothFunctions I G D) ∈
      eigenfunctions j (pairCharacter j χ) (finitePart χ) := by
  refine mem_eigenfunctions.2 ⟨fun X ↦ ?_, fun a ↦ ?_, fun t ↦ ?_⟩
  · rw [derivedAction_characterUnit_eq_smul, pairCharacter_toLieCharacter]
  · rw [rightTranslate_characterUnit, pairCharacter_toMonoidHom_apply]
  · rw [finiteRightTranslate_characterUnit, finitePart_apply]

/-! ### Characters in a space of functions -/

section Realization

open GKModule.CommutingAction

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  {M : GKModule ((Lie.complexAd I G).comp j) V} {N : GKModule ((Lie.complexAd I G).comp j) W}
  {A : M.CommutingAction D} {B : N.CommutingAction D}
  {r : V →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ adelicSmoothFunctions I G D}
  (hr : Function.Injective r)
  (hK : ∀ a v, r (M.ρ a v) = rightTranslate I G D (j a, 1) (r v))
  (hD : ∀ t v, r (A.ρ t v) = finiteRightTranslate I G D t (r v))
include hr hK hD

/-- The joint eigenvectors in a space of functions are the joint eigenfunctions it contains. -/
theorem jointEigenspace_eq_comap_eigenfunctions :
    GKModule.jointEigenspace M.ρ A.ρ ψ η = (eigenfunctions j ψ η).comap r.toLinearMap := by
  ext v
  rw [Submodule.mem_comap, LieModuleHom.coe_toLinearMap, eigenfunctions_def]
  exact (GKModule.apply_mem_jointEigenspace_iff hr ⟨fun a v ↦ by simpa using hK a v⟩
    ⟨fun t v ↦ by simpa using hD t v⟩).symm

/-- **A smooth character defines an irreducible admissible subquotient** of every space of functions
containing it. -/
theorem isIrreducibleAdmissibleSubquotientOf_ofCharacter [SeparatelyContinuousMul D]
    (χ : smoothCharacters I G D)
    (hχ : (characterUnit χ : adelicSmoothFunctions I G D) ∈ r.range) :
    (ofCharacter (pairCharacter j χ) (finitePart χ)).IsIrreducibleAdmissibleSubquotientOf A := by
  refine ⟨isIrreducible_ofCharacter,
    isAdmissible_ofCharacter_iff.2 (isSmoothCharacter_finitePart χ),
    isSubquotientOf_ofCharacter ((Submodule.ne_bot_iff _).2 ?_)⟩
  obtain ⟨v, hv⟩ := (LieModuleHom.mem_range _ _).1 hχ
  refine ⟨v, ?_, fun h ↦ (characterUnit χ).ne_zero (by rw [← hv, h, map_zero])⟩
  rw [jointEigenspace_eq_comap_eigenfunctions hr hK hD, Submodule.mem_comap,
    LieModuleHom.coe_toLinearMap, hv]
  exact characterUnit_mem_eigenfunctions χ

/-- **The trivial representation is an irreducible admissible subquotient** of every space of
functions containing the constants. -/
theorem isIrreducibleAdmissibleSubquotientOf_of_isTrivial
    [LieModule.IsTrivial (ℂ ⊗[ℝ] GroupLieAlgebra I G) W] [N.ρ.IsTrivial] [B.ρ.IsTrivial]
    (h : Module.finrank ℂ W = 1) (h1 : (1 : adelicSmoothFunctions I G D) ∈ r.range) :
    B.IsIrreducibleAdmissibleSubquotientOf A := by
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_eq_succ h
  have hi : B.IsIrreducible := B.isIrreducible (GKModule.isIrreducible_of_finrank_eq_one h)
  have hs : B.IsSubquotientOf A := hi.isSubquotientOf_of_multiplicity_ne_zero <| by
    obtain ⟨v, hv⟩ := (LieModuleHom.mem_range _ _).1 h1
    rw [multiplicity_eq_toENat_rank_jointInvariants h, Ne, Cardinal.toENat_eq_zero,
      Submodule.rank_eq_zero, ← Ne, Submodule.ne_bot_iff]
    refine ⟨v, ?_, fun h0 ↦ one_ne_zero (by rw [← hv, h0, map_zero])⟩
    rw [← jointEigenspace_one, jointEigenspace_eq_comap_eigenfunctions hr hK hD,
      Submodule.mem_comap, LieModuleHom.coe_toLinearMap, hv]
    simpa using characterUnit_mem_eigenfunctions (j := j) (1 : smoothCharacters I G D)
  exact ⟨hi, isAdmissible_of_finiteDimensional _, hs⟩

end Realization

end Monoid

/-! ### Groups `K` that meet every component -/

section Group

variable [Group K] {j : K →* G}
  {ψ : GKModule.PairCharacter ((Lie.complexAd I G).comp j)} {η : D →* ℂˣ}

/-- If `K` meets every connected component of `G`, then a joint eigenfunction of right
differentiation and of right translation by `K` and by `D` is an eigenfunction of right translation
by all of `G × D`. -/
theorem exists_rightTranslate_eq_smul [IsTopologicalGroup G] [FiniteDimensional ℝ E]
    (hj : Subgroup.connectedComponentOfOne G ⊔ j.range = ⊤)
    {f : adelicSmoothFunctions I G D}
    (h𝔤 : ∀ X : GroupLieAlgebra I G, ∃ c : ℂ, derivedAction I G D (1 ⊗ₜ[ℝ] X) f = c • f)
    (hK : ∀ a, ∃ c : ℂ, rightTranslate I G D (j a, 1) f = c • f)
    (hD : ∀ t, ∃ c : ℂ, finiteRightTranslate I G D t f = c • f) (y : G × D) :
    ∃ c : ℂ, rightTranslate I G D y f = c • f := by
  -- The line of `f` is stable under every operator that has `f` as an eigenvector.
  have hS {T : Module.End ℂ (adelicSmoothFunctions I G D)} (hT : ∃ c : ℂ, T f = c • f) :
      Submodule.span ℂ {f} ≤ (Submodule.span ℂ {f}).comap T :=
    (Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_span_singleton.2 (hT.imp fun _ h ↦ h.symm))
  have hy := rightTranslate_mem_of_derivedAction_mem hj (fun X _ hg ↦ hS (h𝔤 X) hg)
    (fun a _ hg ↦ hS (hK a) hg) y.1 _ (hS (hD y.2) (Submodule.mem_span_singleton_self f))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨c, by rw [hc, ← rightTranslate_one_mk, ← mul_apply_eq_comp, ← map_mul]; simp⟩

section Connected

variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
  (hj : Subgroup.connectedComponentOfOne G ⊔ j.range = ⊤)
include hj

/-- **A joint eigenfunction is a multiple of a character.** If `K` meets every connected component
of `G`, then a nonzero smooth function of finite level on which `𝔤`, `K` and `D` act through
characters is a multiple of a smooth character of `G × D`, whose archimedean and finite parts are
the given characters. -/
theorem exists_smoothCharacter_of_mem_eigenfunctions {f : adelicSmoothFunctions I G D}
    (hf : f ∈ eigenfunctions j ψ η) (hf0 : f ≠ 0) :
    ∃ χ : smoothCharacters I G D, pairCharacter j χ = ψ ∧ finitePart χ = η ∧
      f = f.val 1 • (characterUnit χ : adelicSmoothFunctions I G D) := by
  obtain ⟨h𝔤, hK, hD⟩ := mem_eigenfunctions.1 hf
  choose c hc using exists_rightTranslate_eq_smul hj (fun X ↦ ⟨_, h𝔤 _⟩) (fun a ↦ ⟨_, hK a⟩)
    fun t ↦ ⟨_, hD t⟩
  have hv (y : G × D) : f.val y = c y * f.val 1 := by
    simpa using congrArg (fun u : adelicSmoothFunctions I G D ↦ u.val 1) (hc y)
  have h1 : f.val 1 ≠ 0 := fun h ↦ hf0 (Subtype.ext (funext fun y ↦ by simp [hv y, h]))
  let χ₀ := (rightTranslate I G D).unitHomOfJointEigenvector c f hf0
    fun y ↦ Module.End.mem_eigenspace_iff.2 (hc y)
  have hχ₀ (y) : (χ₀ y : ℂ) = c y := MonoidHom.unitHomOfJointEigenvector_apply ..
  let χ : smoothCharacters I G D := ⟨χ₀, mem_smoothCharacters.2 <| by
    convert ((f.val 1)⁻¹ • f).property using 1
    ext y
    simp [hχ₀, hv y, mul_comm, h1]⟩
  have hfχ : f = f.val 1 • (characterUnit χ : adelicSmoothFunctions I G D) :=
    Subtype.ext (funext fun y ↦ by simp [χ, hχ₀, hv y, mul_comm])
  have hmem : f ∈ eigenfunctions j (pairCharacter j χ) (finitePart χ) := by
    rw [hfχ]
    exact Submodule.smul_mem _ _ (characterUnit_mem_eigenfunctions χ)
  rw [eigenfunctions_def] at hf hmem
  obtain ⟨h₁, h₂⟩ := GKModule.eq_and_eq_of_mem_jointEigenspace hf0 hmem hf
  exact ⟨χ, h₁, h₂, hfχ⟩

/-- The joint eigenfunctions for the two parts of a smooth character `χ` are the multiples of
`χ`. -/
theorem eigenfunctions_eq_span (χ : smoothCharacters I G D) :
    eigenfunctions j (pairCharacter j χ) (finitePart χ) =
      Submodule.span ℂ {(characterUnit χ : adelicSmoothFunctions I G D)} := by
  refine le_antisymm (fun f hf ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (characterUnit_mem_eigenfunctions χ))
  -- The difference of `f` and the multiple of `χ` with the same value at `1` vanishes.
  refine Submodule.mem_span_singleton.2 ⟨f.val 1, (sub_eq_zero.1 ?_).symm⟩
  by_contra h
  obtain ⟨φ, -, -, hφ⟩ := exists_smoothCharacter_of_mem_eigenfunctions hj
    (sub_mem hf ((eigenfunctions j _ _).smul_mem (f.val 1) (characterUnit_mem_eigenfunctions χ))) h
  exact h (hφ.trans (by simp))

/-- **A smooth character is determined by its archimedean and finite parts**, that is, by its
differential and its restrictions to `K` and to `D`, if `K` meets every connected component of
`G`. -/
theorem pairCharacter_prod_finitePart_injective : Function.Injective
    ((pairCharacter (I := I) (D := D) j).prod finitePart) := by
  intro χ φ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only [MonoidHom.prod_apply] at h₁ h₂
  have hmem := characterUnit_mem_eigenfunctions (j := j) χ
  rw [h₁, h₂, eigenfunctions_eq_span hj] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hv (y : G × D) : c * φ.val y = χ.val y := by
    simpa using congrArg (fun u : adelicSmoothFunctions I G D ↦ u.val y) hc
  have hc1 : c = 1 := by simpa using hv 1
  exact Subtype.ext (MonoidHom.ext fun y ↦ Units.ext (by simpa [hc1] using (hv y).symm))

end Connected

/-- **Finiteness under all of `G × D` is automatic** for commutative `G` and `D`: let `K` meet every
connected component of `G`, and let `Γ` be a subgroup of `G × D` whose projection to `D` has finite
index modulo every open subgroup of `D`. Then a left `Γ`-invariant smooth function of finite level
that is finite under `K` and under the centre of the enveloping algebra is finite under right
translation by `G × D`. -/
theorem isGFinite_rightTranslate_of_isCenterFinite [IsTopologicalGroup G] [FiniteDimensional ℝ E]
    [IsMulCommutative G] [IsMulCommutative D]
    (hj : Subgroup.connectedComponentOfOne G ⊔ j.range = ⊤) {Γ : Subgroup (G × D)}
    (hΓ : ∀ J : OpenSubgroup D, (Γ.map (MonoidHom.snd G D) ⊔ J).FiniteIndex)
    {f : adelicSmoothFunctions I G D}
    (hK : Representation.IsGFinite ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp j)) f)
    (hf : UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f)
    (hfΓ : f ∈ leftInvariant I Γ) : (rightTranslate I G D).IsGFinite f := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let r := (kFiniteFunctions I D j).incl
  have hr (w : kFiniteFunctions I D j) : r.toLinearMap w = w.val := by
    rw [LieModuleHom.coe_toLinearMap, LieSubmodule.incl_apply]
  obtain ⟨S, _, hvS, h𝔤, hKS⟩ := (kFiniteModule I D j).exists_finiteDimensional_lie_mem_ρ_mem
    (v := ⟨f, mem_kFiniteFunctions.2 hK⟩)
    (.of_injective (f := r) (by rwa [LieSubmodule.incl_apply]) (LieSubmodule.injective_incl _))
  refine isGFinite_rightTranslate_of_mem_leftInvariant (S := S.map r.toLinearMap) hΓ
    (rightTranslate_mem_of_derivedAction_mem hj ?_ ?_) ⟨_, hvS, hr _⟩ hfΓ
  · rintro X _ ⟨w, hw, rfl⟩
    exact ⟨_, h𝔤 (1 ⊗ₜ X) w hw, by
      rw [LieModuleHom.coe_toLinearMap, r.map_lie, lie_eq_derivedAction]⟩
  · rintro a _ ⟨w, hw, rfl⟩
    exact ⟨_, hKS a w hw, by rw [hr, hr, coe_kFiniteModule_ρ_apply]⟩

section Realization

open GKModule.CommutingAction

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  {M : GKModule ((Lie.complexAd I G).comp j) V} {N : GKModule ((Lie.complexAd I G).comp j) W}
  {A : M.CommutingAction D} {B : N.CommutingAction D}
  {r : V →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ adelicSmoothFunctions I G D}
  (hr : Function.Injective r)
  (hK : ∀ a v, r (M.ρ a v) = rightTranslate I G D (j a, 1) (r v))
  (hD : ∀ t v, r (A.ρ t v) = finiteRightTranslate I G D t (r v))
include hr hK hD

variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
  (hj : Subgroup.connectedComponentOfOne G ⊔ j.range = ⊤)
include hj

/-- **A smooth character occurs with multiplicity one** in every space of functions containing it,
if `K` meets every connected component of `G`. The functions on which the joint action is given by
the character are its multiples, by `TauCeti.adelicSmoothFunctions.eigenfunctions_eq_span`. -/
theorem multiplicity_ofCharacter_eq_one (χ : smoothCharacters I G D)
    (hχ : (characterUnit χ : adelicSmoothFunctions I G D) ∈ r.range) :
    A.multiplicity (ofCharacter (pairCharacter j χ) (finitePart χ)) = 1 := by
  obtain ⟨v, hv⟩ := (LieModuleHom.mem_range _ _).1 hχ
  have hv0 : v ≠ 0 := fun h ↦ (characterUnit χ).ne_zero (by rw [← hv, h, map_zero])
  have h : GKModule.jointEigenspace M.ρ A.ρ (pairCharacter j χ) (finitePart χ) =
      Submodule.span ℂ {v} := by
    rw [jointEigenspace_eq_comap_eigenfunctions hr hK hD, eigenfunctions_eq_span hj, ← hv,
      ← LieModuleHom.coe_toLinearMap, ← Set.image_singleton, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective hr]
  rw [multiplicity_ofCharacter, h, ← Module.finrank_eq_rank, finrank_span_singleton hv0]
  simp

/-- **The joint invariants of a space of functions are its constant functions**, if `K` meets every
connected component of `G`. -/
theorem mem_jointInvariants_iff_exists_algebraMap_eq {v : V} :
    v ∈ A.jointInvariants ↔ ∃ c : ℂ, algebraMap ℂ (adelicSmoothFunctions I G D) c = r v := by
  have h := eigenfunctions_eq_span hj (1 : smoothCharacters I G D)
  rw [map_one, map_one] at h
  rw [← jointEigenspace_one, jointEigenspace_eq_comap_eigenfunctions hr hK hD, h]
  simp [Submodule.mem_span_singleton, Algebra.algebraMap_eq_smul_one]

/-- **The trivial representation has multiplicity one** in every space of functions containing the
constants, if `K` meets every connected component of `G`. By
`TauCeti.adelicSmoothFunctions.mem_jointInvariants_iff_exists_algebraMap_eq` it occurs as the
constant functions. -/
theorem multiplicity_eq_one_of_isTrivial
    [LieModule.IsTrivial (ℂ ⊗[ℝ] GroupLieAlgebra I G) W] [N.ρ.IsTrivial] [B.ρ.IsTrivial]
    (h : Module.finrank ℂ W = 1) (h1 : (1 : adelicSmoothFunctions I G D) ∈ r.range) :
    A.multiplicity B = 1 := by
  have h2 := multiplicity_ofCharacter_eq_one hr hK hD hj (1 : smoothCharacters I G D)
    (by simpa using h1)
  rwa [map_one, map_one, multiplicity_ofCharacter, jointEigenspace_one,
    ← multiplicity_eq_toENat_rank_jointInvariants (B := B) h] at h2

/-- **Finiteness under the finite adelic points is automatic** for commutative `G` and `D`: let `K`
meet every connected component of `G`, and let `Γ` be a subgroup of `G × D` whose projection to `D`
has finite index modulo every open subgroup of `D`. Then a left `Γ`-invariant function in a space
of functions that is finite under the centre of the enveloping algebra is finite under translation
by `D`. -/
theorem isGFinite_of_mem_leftInvariant [IsMulCommutative G] [IsMulCommutative D]
    {Γ : Subgroup (G × D)}
    (hΓ : ∀ J : OpenSubgroup D, (Γ.map (MonoidHom.snd G D) ⊔ J).FiniteIndex) {v : V}
    (hv : UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) v)
    (hvΓ : r v ∈ leftInvariant I Γ) : A.ρ.IsGFinite v := by
  have h := (isGFinite_rightTranslate_of_isCenterFinite hj hΓ
    ((M.isGFinite v).map ⟨r.toLinearMap, fun a ↦ LinearMap.ext (hK a)⟩) (hv.map r) hvΓ).comp
      (MonoidHom.inr G D)
  rw [show (rightTranslate I G D).comp (MonoidHom.inr G D) = finiteRightTranslate I G D from
    MonoidHom.ext rightTranslate_one_mk] at h
  exact h.of_injective ⟨r.toLinearMap, fun t ↦ LinearMap.ext (hD t)⟩ hr

/-- **The irreducible admissible subquotients of a space of functions on a commutative group are its
characters.** Let `G` and `D` be commutative, let `K` meet every connected component of `G`, and let
`A` be a space of smooth functions of finite level on `G × D` that are finite under the centre of
the enveloping algebra and under translation by `D`. Then a joint module is an irreducible
admissible subquotient of `A` exactly when it is the one-dimensional module of a smooth character
lying in `A`, and that character is unique. -/
theorem isIrreducibleAdmissibleSubquotientOf_iff_existsUnique_smoothCharacter
    [SeparatelyContinuousMul D] [IsMulCommutative G] [IsMulCommutative D]
    (h𝔤 : ∀ v : V, UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) v)
    (hfin : ∀ v, A.ρ.IsGFinite v) :
    B.IsIrreducibleAdmissibleSubquotientOf A ↔
      ∃! χ : smoothCharacters I G D,
        (characterUnit χ : adelicSmoothFunctions I G D) ∈ r.range ∧
          (ofCharacter (pairCharacter j χ) (finitePart χ)).IsEquivalent B := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- `K` acts through the commutative group `G`.
  have hcomm (a b : K) : Commute (M.ρ a) (M.ρ b) := LinearMap.ext fun v ↦ hr <| by
    simp only [mul_apply_eq_comp, hK]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm']
  constructor
  · intro h
    have h1 := h.isIrreducible.finrank_eq_one_of_isSubquotientOf h.isSubquotientOf hcomm h𝔤 hfin
    obtain ⟨ψ, η, htop⟩ := B.exists_jointEigenspace_eq_top h1
    have he := (isEquivalent_ofCharacter_iff h1).2 htop
    have hne := (isSubquotientOf_ofCharacter_iff hcomm h𝔤 hfin).1
      (he.isSubquotientOf_iff.2 h.isSubquotientOf)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
    rw [jointEigenspace_eq_comap_eigenfunctions hr hK hD, Submodule.mem_comap,
      LieModuleHom.coe_toLinearMap] at hv
    obtain ⟨χ, rfl, rfl, hχ⟩ := exists_smoothCharacter_of_mem_eigenfunctions hj hv
      ((map_ne_zero_iff r hr).2 hv0)
    refine ⟨χ, ⟨?_, he⟩, fun φ ⟨_, he'⟩ ↦ ?_⟩
    · have hc : (r v).val 1 ≠ 0 := fun h0 ↦
        (map_ne_zero_iff r hr).2 hv0 (hχ.trans (by rw [h0, zero_smul]))
      rw [← inv_smul_smul₀ hc (characterUnit χ : adelicSmoothFunctions I G D), ← hχ, ← map_smul]
      exact (LieModuleHom.mem_range _ _).2 ⟨_, rfl⟩
    · have := h.isIrreducible.nontrivial
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have htop' := (isEquivalent_ofCharacter_iff h1).1 he'
      obtain ⟨h₁, h₂⟩ := GKModule.eq_and_eq_of_mem_jointEigenspace hw
        (htop' ▸ Submodule.mem_top) (htop ▸ Submodule.mem_top)
      exact pairCharacter_prod_finitePart_injective hj (Prod.ext h₁ h₂)
  · rintro ⟨χ, ⟨hχ, he⟩, -⟩
    exact he.isIrreducibleAdmissibleSubquotientOf_iff.1
      (isIrreducibleAdmissibleSubquotientOf_ofCharacter hr hK hD χ hχ)

end Realization

end Group

end TauCeti.adelicSmoothFunctions
