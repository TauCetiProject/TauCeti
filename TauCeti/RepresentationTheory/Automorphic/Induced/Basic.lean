/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Comap
public import TauCeti.RepresentationTheory.Automorphic.KFinite

/-!
# The joint module induced from a space of functions on a subgroup

Let `G` be the archimedean group, `D` the group of finite adelic points and `κ : K → G` a
homomorphism, such as the inclusion of a maximal compact subgroup. Let `φ : P → G` and
`ψ : D' → D` be homomorphisms, such as the inclusions of the archimedean and the finite adelic
points of a parabolic subgroup, and let `W` be a space of smooth functions of finite level on
`P × D'`. The *induced module* `induced κ φ ψ W` is the largest space of `K`-finite smooth
functions of finite level on `G × D` that is stable under `𝔤`, `K` and `D` and whose members
restrict to elements of `W`.

For a parabolic subgroup with Levi quotient `M` and a space `W` of functions on `P(𝔸)` inflated from
automorphic forms on `M(𝔸)`, this is the space of functions that Langlands induces globally from
`W`. The modulus character is not built in: normalised induction is obtained by twisting `W`.

The definition gives the universal property at once: a jointly stable space of functions lies in
the induced module exactly when its members restrict to elements of `W`
(`le_induced_iff`), and a joint intertwiner `F` takes values in the induced module exactly when the
restrictions of the `F v` lie in `W` (`range_le_induced_iff`). The stability under `D` need not be
assumed if right translation by `D` preserves the functions which restrict to elements of `W`
(`le_induced_iff_of_forall_rightTranslate_mem`).

The classical description is by restrictions of translates. If `W` is stable under the Lie algebra
of `P`, and the Lie algebra of `G` is spanned by the image of that of `P` and by the directions
whose one-parameter subgroups lie in the image of `K`, then a `K`-finite function `f` lies in the
induced module exactly when `x ↦ f (φ x.1 * κ k, ψ x.2 * t)` lies in `W` for all `k` and `t`
(`mem_induced_iff`). The condition on the Lie algebras is the infinitesimal Iwasawa decomposition;
the content of the statement is that this space of functions is stable under `𝔤`.

If moreover `G` is the product of the images of `P` and `K`, a function is determined by these
restrictions (`ext_of_comap_rightTranslate_eq`), and equivariance of `W` under left translation
passes to the induced module (`apply_mul_of_mem_induced`, `mem_leftInvariant_of_mem_induced`). This
covers both invariance under rational points and a specified central character.

## Main definitions

* `TauCeti.adelicSmoothFunctions.induced κ φ ψ W`: the induced joint module.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* R. P. Langlands, *On the notion of an automorphic representation*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), pp. 203–207.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {K : Type*} [Monoid K] {κ : K →* G}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {D' : Type*} [Group D'] [TopologicalSpace D']

section Definition

variable [Monoid P] {φ : ContMDiffMonoidMorphism I' I ∞ P G} {ψ : D' →ₜ* D}
  {W W' : Submodule ℂ (adelicSmoothFunctions I' P D')}

variable (κ φ ψ W) in
/-- The **induced module** of a space `W` of functions on `P × D'`: the largest space of
`K`-finite smooth functions of finite level on `G × D`, stable under `𝔤`, `K` and `D`, whose
members restrict to elements of `W`. -/
def induced : GKSubmodule (kFiniteModule I D κ) :=
  sSup {U | (kFiniteAction I D κ).IsStable U ∧ ∀ f ∈ U, comap φ ψ f.val ∈ W}

variable (κ φ ψ W) in
/-- The induced module is stable under the finite adelic points. -/
theorem isStable_induced : (kFiniteAction I D κ).IsStable (induced κ φ ψ W) :=
  GKModule.CommutingAction.isStable_sSup fun _ hU ↦ hU.1

/-- If all members of the submodules in `S` restrict to elements of `W`, so do those of `sSup S`. -/
private theorem comap_mem_of_mem_sSup {S : Set (GKSubmodule (kFiniteModule I D κ))}
    (hS : ∀ U ∈ S, ∀ f ∈ U, comap φ ψ f.val ∈ W) {f : kFiniteFunctions I D κ} (hf : f ∈ sSup S) :
    comap φ ψ f.val ∈ W := by
  let L := W.comap ((comap φ ψ).toLinearMap ∘ₗ (kFiniteFunctions I D κ).incl.toLinearMap)
  have hL (f) : f ∈ L ↔ comap φ ψ f.val ∈ W := by
    rw [Submodule.mem_comap, LinearMap.comp_apply, LieModuleHom.coe_toLinearMap,
      LieSubmodule.incl_apply, AlgHom.toLinearMap_apply]
  have h : (sSup S).toLieSubmodule.toSubmodule ≤ L := by
    simp only [GKSubmodule.toLieSubmodule_sSup, LieSubmodule.iSup_toSubmodule]
    exact iSup₂_le fun U hU f hf ↦ (hL f).2 (hS U hU f (by simpa using hf))
  exact (hL f).1 (h (by rwa [LieSubmodule.mem_toSubmodule, GKSubmodule.mem_toLieSubmodule]))

/-- The members of the induced module restrict to elements of `W`. -/
theorem comap_mem_of_mem_induced {f : kFiniteFunctions I D κ} (hf : f ∈ induced κ φ ψ W) :
    comap φ ψ f.val ∈ W := by
  rw [induced] at hf
  refine comap_mem_of_mem_sSup (fun U hU ↦ ?_) hf
  exact hU.2

/-- **The universal property of the induced module**: a jointly stable space of functions lies in it
exactly when the members restrict to elements of `W`. -/
theorem le_induced_iff {U : GKSubmodule (kFiniteModule I D κ)}
    (hU : (kFiniteAction I D κ).IsStable U) :
    U ≤ induced κ φ ψ W ↔ ∀ f ∈ U, comap φ ψ f.val ∈ W :=
  ⟨fun h _ hf ↦ comap_mem_of_mem_induced (h hf), fun h ↦ le_sSup ⟨hU, h⟩⟩

/-- **The universal property for submodules not assumed to be stable under `D`.** Suppose that right
translation by `D` preserves the `K`-finite functions which restrict to elements of `W`. Then every
`(𝔤, K)`-submodule whose members restrict to elements of `W` lies in the induced module. -/
theorem le_induced_iff_of_forall_rightTranslate_mem {U : GKSubmodule (kFiniteModule I D κ)}
    (hW : ∀ (t : D) (f : kFiniteFunctions I D κ), comap φ ψ f.val ∈ W →
      comap φ ψ (rightTranslate I G D (1, t) f.val) ∈ W) :
    U ≤ induced κ φ ψ W ↔ ∀ f ∈ U, comap φ ψ f.val ∈ W := by
  refine ⟨fun h _ hf ↦ comap_mem_of_mem_induced (h hf), fun h ↦ ?_⟩
  -- The sum of all such submodules is stable, since `D` permutes them.
  let S : Set (GKSubmodule (kFiniteModule I D κ)) := {U | ∀ f ∈ U, comap φ ψ f.val ∈ W}
  refine (le_sSup (show U ∈ S from h)).trans
    ((le_induced_iff ?_).2 fun f hf ↦ comap_mem_of_mem_sSup (fun _ hU ↦ hU) hf)
  refine (GKModule.CommutingAction.isStable_iff _).2 fun t f hf ↦ ?_
  have hle : sSup S ≤ (sSup S).comap ((kFiniteAction I D κ).toHom t) := by
    refine sSup_le fun U' hU' f hf ↦ GKSubmodule.mem_comap.2 ?_
    refine le_sSup (a := (((kFiniteAction I D κ).toHom t).comp U'.incl).range) ?_
      (GKModule.Hom.mem_range.2 ⟨⟨f, hf⟩, by simp⟩)
    intro g hg
    obtain ⟨u, rfl⟩ := GKModule.Hom.mem_range.1 hg
    have hu := hW t u.val (hU' u.val u.property)
    simpa [rightTranslate_one_mk] using hu
  simpa using GKSubmodule.mem_comap.1 (hle hf)

/-- **Intertwiners into the induced module**: a joint intertwiner takes values in the induced module
exactly when the restrictions of its values lie in `W`. -/
theorem range_le_induced_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V] [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
    {N : GKModule ((Lie.complexAd I G).comp κ) V} {B : N.CommutingAction D}
    {F : N.Hom (kFiniteModule I D κ)}
    (hF : B.ρ.IsIntertwiningMap (kFiniteAction I D κ).ρ F.toLieModuleHom.toLinearMap) :
    F.range ≤ induced κ φ ψ W ↔ ∀ v, comap φ ψ (F v).val ∈ W := by
  rw [le_induced_iff hF.isStable_range]
  exact ⟨fun h v ↦ h _ (GKModule.Hom.mem_range.2 ⟨v, rfl⟩), fun h f hf ↦ by
    obtain ⟨v, rfl⟩ := GKModule.Hom.mem_range.1 hf
    exact h v⟩

/-- Induction preserves inclusions. -/
@[gcongr]
theorem induced_mono (h : W ≤ W') : induced κ φ ψ W ≤ induced κ φ ψ W' :=
  (le_induced_iff (isStable_induced κ φ ψ W)).2 fun _ hf ↦ h (comap_mem_of_mem_induced hf)

/-- Induction from the space of all functions gives all `K`-finite functions. -/
@[simp]
theorem induced_top : induced κ φ ψ (⊤ : Submodule ℂ (adelicSmoothFunctions I' P D')) = ⊤ :=
  top_le_iff.1 ((le_induced_iff (kFiniteAction I D κ).isStable_top).2 fun _ _ ↦ Submodule.mem_top)

/-- Induction commutes with arbitrary intersections. -/
theorem induced_iInf {ι : Sort*} (W : ι → Submodule ℂ (adelicSmoothFunctions I' P D')) :
    induced κ φ ψ (⨅ i, W i) = ⨅ i, induced κ φ ψ (W i) := by
  refine le_antisymm (le_iInf fun i ↦ induced_mono (iInf_le W i)) ?_
  refine (le_induced_iff (GKModule.CommutingAction.isStable_iInf
    fun i ↦ isStable_induced κ φ ψ (W i))).2 fun f hf ↦ ?_
  exact (Submodule.mem_iInf _).2 fun i ↦
    comap_mem_of_mem_induced (GKSubmodule.mem_iInf.1 hf i)

/-- Induction commutes with intersections. -/
theorem induced_inf : induced κ φ ψ (W ⊓ W') = induced κ φ ψ W ⊓ induced κ φ ψ W' := by
  simp only [inf_eq_iInf, induced_iInf, Bool.apply_cond (induced κ φ ψ)]

/-- The restrictions of all translates of a member of the induced module by `K` and by the finite
adelic points lie in `W`. -/
theorem comap_rightTranslate_mem_of_mem_induced {f : kFiniteFunctions I D κ}
    (hf : f ∈ induced κ φ ψ W) (k : K) (t : D) :
    comap φ ψ (rightTranslate I G D (κ k, t) f.val) ∈ W := by
  have h := comap_mem_of_mem_induced
    ((GKModule.CommutingAction.isStable_iff _).1 (isStable_induced κ φ ψ W) t
      ((induced κ φ ψ W).apply_mem k hf))
  rwa [coe_kFiniteAction_ρ_apply, coe_kFiniteModule_ρ_apply, ← rightTranslate_one_mk,
    rightTranslate_rightTranslate, Prod.mk_mul_mk, one_mul, mul_one] at h

end Definition

section Values

variable [Monoid P] {φ : ContMDiffMonoidMorphism I' I ∞ P G} {ψ : D' →ₜ* D}
  {W : Submodule ℂ (adelicSmoothFunctions I' P D')}

/-- Induction from the zero space gives the zero module. -/
theorem induced_bot (hG : ∀ g : G, ∃ p k, φ p * κ k = g) :
    induced κ φ ψ (⊥ : Submodule ℂ (adelicSmoothFunctions I' P D')) = ⊥ := by
  refine le_bot_iff.1 fun f hf ↦ GKSubmodule.mem_bot.2 (Subtype.ext ?_)
  refine ext_of_comap_rightTranslate_eq (φ := φ) (ψ := ψ) hG fun k t ↦ ?_
  rw [(Submodule.mem_bot ℂ).1 (comap_rightTranslate_mem_of_mem_induced hf k t)]
  simp

/-- **Left equivariance passes to the induced module.** If left translation by `y` multiplies the
elements of `W` by the scalar `c`, then left translation by the image of `y` multiplies the members
of the induced module by `c`. For `y` central in a Levi subgroup this is the condition of a
specified central character. -/
theorem apply_mul_of_mem_induced (hG : ∀ g : G, ∃ p k, φ p * κ k = g) {y : P × D'} {c : ℂ}
    (hW : ∀ w ∈ W, ∀ x, w.val (y * x) = c * w.val x) {f : kFiniteFunctions I D κ}
    (hf : f ∈ induced κ φ ψ W) (x : G × D) :
    f.val.val ((φ y.1, ψ y.2) * x) = c * f.val.val x := by
  obtain ⟨g, t⟩ := x
  obtain ⟨p, k, rfl⟩ := hG g
  simpa [mul_assoc] using hW _ (comap_rightTranslate_mem_of_mem_induced hf k t) (p, 1)

/-- If the elements of `W` are left invariant under `Γ`, then the members of the induced module are
left invariant under the image of `Γ`. -/
theorem mem_leftInvariant_of_mem_induced {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    [Group P] {φ : ContMDiffMonoidMorphism I' I ∞ P G}
    {W : Submodule ℂ (adelicSmoothFunctions I' P D')}
    (hG : ∀ g : G, ∃ p k, φ p * κ k = g) {Γ : Subgroup (P × D')} (hW : W ≤ leftInvariant I' Γ)
    {f : kFiniteFunctions I D κ} (hf : f ∈ induced κ φ ψ W) :
    f.val ∈ leftInvariant I (Γ.map (φ.toMonoidHom.prodMap ψ.toMonoidHom)) := by
  rw [mem_leftInvariant_iff]
  rintro _ ⟨γ, hγ, rfl⟩ x
  simpa [Prod.map] using apply_mul_of_mem_induced hG (y := γ) (c := 1)
    (fun w hw x ↦ by simpa using mem_leftInvariant_iff.1 (hW hw) γ hγ x) hf x

end Values

section Criterion

variable [CompleteSpace E'] [Group P] [LieGroup I' ∞ P]
  {φ : ContMDiffMonoidMorphism I' I ∞ P G} {ψ : D' →ₜ* D}

attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The bracket with a member of a space of functions, all of whose translates by `K` restrict to
elements of `W`, restricts to an element of `W`. -/
private theorem comap_lie_mem [T2Space G]
    {W : LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' P) (adelicSmoothFunctions I' P D')}
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ kFiniteFunctions I D κ)
    (hW : ∀ k, comap φ ψ (rightTranslate I G D (κ k, 1) f) ∈ W)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) : comap φ ψ ⁅X, f⁆ ∈ W := by
  -- The space of `X` with this property is complex linear, so real tangent vectors suffice.
  let M : Submodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    { carrier := {X | comap φ ψ ⁅X, f⁆ ∈ W}
      add_mem' hX hY := by
        simpa [lie_eq_derivedAction] using add_mem hX hY
      zero_mem' := by simp [lie_eq_derivedAction]
      smul_mem' c X hX := by simpa [lie_eq_derivedAction] using W.smul_mem c hX }
  -- This is the definition of the carrier of `M`.
  have hM (X) : X ∈ M ↔ comap φ ψ ⁅X, f⁆ ∈ W := Iff.rfl
  have hM' (Y) : Y ∈ (M.restrictScalars ℝ).comap (TensorProduct.mk ℝ ℂ (GroupLieAlgebra I G) 1) ↔
      comap φ ψ ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, f⁆ ∈ W := by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply, hM]
  have h : ⊤ ≤ (M.restrictScalars ℝ).comap (TensorProduct.mk ℝ ℂ (GroupLieAlgebra I G) 1) := by
    rw [← h𝔤, sup_le_iff, Submodule.span_le]
    constructor
    · -- Directions from `P`: restriction intertwines the derivatives, and `W` is a Lie module.
      rintro _ ⟨Z, rfl⟩
      have h1 := hW 1
      rw [map_one, ← Prod.one_eq_mk, map_one, one_apply_eq_self] at h1
      have h2 := W.lie_mem (x := 1 ⊗ₜ[ℝ] Z) h1
      rw [← comap_lie, LinearMap.baseChange_tmul] at h2
      exact (hM' _).2 h2
    · -- Directions from `K`: the span of the `K`-orbit is finite-dimensional.
      intro Y hY
      let F := Submodule.span ℂ (Set.range fun k ↦ rightTranslate I G D (κ k, 1) f)
      have : FiniteDimensional ℂ F := mem_kFiniteFunctions_iff_finiteDimensional_span.1 hf
      have hFW : F ≤ W.toSubmodule.comap (comap φ ψ).toLinearMap :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦ by simpa using hW k)
      have hfF : f ∈ F := Submodule.subset_span
        ⟨1, Subtype.ext (funext fun x ↦ by simp)⟩
      have hY' : derivedAction I G D (1 ⊗ₜ[ℝ] Y) f ∈ F := by
        refine derivedAction_mem_of_forall_rightTranslate_mem (fun s ↦ ?_) hfF
        obtain ⟨k, hk⟩ := hY s
        rw [← hk]
        have hk' : F ≤ F.comap (rightTranslate I G D (κ k, 1)) := by
          refine Submodule.span_le.2 (Set.range_subset_iff.2 fun k' ↦ Submodule.mem_comap.2 ?_)
          exact Submodule.subset_span ⟨k * k', Subtype.ext (funext fun x ↦ by simp [mul_assoc])⟩
        exact fun w hw ↦ Submodule.mem_comap.1 (hk' hw)
      rw [SetLike.mem_coe, hM', lie_eq_derivedAction]
      simpa using hFW hY'
  rw [← hM]
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    exact M.smul_mem z (h (Submodule.mem_top (x := X)))
  | add X Y hX hY => exact M.add_mem hX hY

/-- **The induced module in terms of restrictions of translates.** Let `W` be stable under the Lie
algebra of `P`, and let the Lie algebra of `G` be spanned by the image of that of `P` and by the
directions whose one-parameter subgroups lie in the image of `K`. Then a `K`-finite function `f`
lies in the induced module exactly when `x ↦ f (φ x.1 * κ k, ψ x.2 * t)` lies in `W` for all
`k` and `t`. -/
theorem mem_induced_iff [T2Space G]
    {W : LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' P) (adelicSmoothFunctions I' P D')}
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤)
    {f : kFiniteFunctions I D κ} :
    f ∈ induced κ φ ψ W.toSubmodule ↔
      ∀ k t, comap φ ψ (rightTranslate I G D (κ k, t) f.val) ∈ W := by
  refine ⟨fun hf k t ↦ comap_rightTranslate_mem_of_mem_induced hf k t, fun hf ↦ ?_⟩
  have hmul (k k' : K) (t t' : D) (f : adelicSmoothFunctions I G D) :
      rightTranslate I G D (κ k, t) (rightTranslate I G D (κ k', t') f) =
        rightTranslate I G D (κ (k * k'), t * t') f := by
    rw [rightTranslate_rightTranslate, Prod.mk_mul_mk, map_mul]
  let U : GKSubmodule (kFiniteModule I D κ) :=
    { toLieSubmodule :=
        { carrier := {f | ∀ k t, comap φ ψ (rightTranslate I G D (κ k, t) f.val) ∈ W}
          add_mem' hf hf' k t := by simpa using add_mem (hf k t) (hf' k t)
          zero_mem' k t := by simp
          smul_mem' c f hf k t := by simpa using W.smul_mem c (hf k t)
          lie_mem {X f} hf k t := by
            have h := comap_lie_mem h𝔤 (rightTranslate_mem_kFiniteFunctions f.property k t)
              (fun k' ↦ by rw [hmul, one_mul]; exact hf (k' * k) t) (Lie.complexAd I G (κ k) X)
            rwa [← rightTranslate_lie (κ k, t), ← LieSubmodule.coe_bracket] at h }
      apply_mem k f hf k' t := by
        rw [coe_kFiniteModule_ρ_apply, hmul, mul_one]
        exact hf (k' * k) t }
  -- This is the definition of the carrier of `U`.
  have hU (f) : f ∈ U ↔ ∀ k t, comap φ ψ (rightTranslate I G D (κ k, t) f.val) ∈ W := Iff.rfl
  refine (le_induced_iff (U := U) ?_).2 (fun f hf ↦ by simpa using (hU f).1 hf 1 1) ((hU f).2 hf)
  refine (GKModule.CommutingAction.isStable_iff _).2 fun t f hf ↦ (hU _).2 fun k t' ↦ ?_
  rw [coe_kFiniteAction_ρ_apply, ← rightTranslate_one_mk, ← map_one κ, hmul, mul_one]
  exact (hU f).1 hf k (t' * t)

end Criterion

end TauCeti.adelicSmoothFunctions
