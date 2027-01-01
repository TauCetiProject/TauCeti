/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.Induced.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
import TauCeti.RepresentationTheory.Automorphic.Induced.Constituent

/-!
# Automorphic representations occur in cusp forms along a parabolic subgroup

Let `G` be a connected reductive group over a number field `K`, let `P` be a parabolic subgroup over
`K` and `N` its unipotent radical. A *cusp form along `P`* is an automorphic form on
`N(𝔸_K) P(K) \ G(𝔸_K)` whose constant term along every parabolic subgroup properly contained in
`P` vanishes. For `P = G` these are the cusp forms. In general, the restriction of such a function
to a coset of `P(𝔸_K)` is a function on `N(𝔸_K) P(K) \ P(𝔸_K) = M(K) \ M(𝔸_K)` with vanishing
constant terms, for the Levi quotient `M` of `P`. So this is the space in which the representations
induced from the cuspidal representations of `M(𝔸_K)` are realised.

Langlands proved that every automorphic representation is a constituent of a representation induced
from a cuspidal one. This file proves the first half of the argument: every irreducible subquotient
of a space of automorphic forms on `G(K) \ G(𝔸_K)` is a subquotient of the cusp forms along some
parabolic subgroup `P`. The map from the one space to the other is the constant term along `P`. By
transitivity of constant terms, its values are cusp forms along `P` on those automorphic forms whose
constant terms along the smaller parabolic subgroups vanish. The second half, which is not treated
here, decomposes the cusp forms on the Levi quotient into irreducible representations.

The argument uses finitely many parabolic subgroups, one for each conjugacy class under `G(K)`. That
there are only finitely many classes is a theorem of Borel and Tits, and here it is a hypothesis: a
finite set `S` that contains a conjugate of every parabolic subgroup. The space of automorphic forms
enters through an arbitrary jointly stable submodule `V` of the `K_∞`-finite functions, all of whose
members are automorphic forms. It is not claimed that the space of all automorphic forms is stable
under the Lie algebra. Closed subgroups are given by Hopf ideals, which reverses inclusions: `P < Q`
means that the subgroup `Q` is properly contained in `P`, and `⊥` is the whole group.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.cuspFormsAlong`: the space of cusp forms along `P`.
* `TauCeti.AdelicPoints.AutomorphicData.cuspFormsAlongModule`: its largest subspace stable under the
  Lie algebra, `K_∞` and `G(𝔸_{K,f})`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.cuspFormsAlong_bot`: for `P = G` these are the cusp forms.
* `TauCeti.AdelicPoints.AutomorphicData.constantTerm_mem_cuspFormsAlong_iff`: the constant term
  along `P` of an automorphic form `f` is a cusp form along `P` exactly when `f_Q = 0` for all
  parabolic `Q ⊊ P`.
* `TauCeti.AdelicPoints.AutomorphicData.rightTranslate_mem_cuspFormsAlong`: right translation by the
  normaliser of `K_∞` and by `G(𝔸_{K,f})` preserves the cusp forms along `P`.
* `AutomorphicData.exists_isSubquotientOf_cuspFormsAlongModule` and
  `AutomorphicData.exists_isIrreducibleAdmissibleSubquotientOf_cuspFormsAlongModule`: irreducible
  subquotients of spaces of automorphic forms occur in the cusp forms along some `P`.

## References

* R. P. Langlands, *On the notion of an automorphic representation*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), Proposition 2, p. 204.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995), I.2.17
  and I.2.18.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat TauCeti.GKModule
open scoped ContDiff Manifold NumberField.InfinitePlace.Completion TensorProduct

universe u

namespace TauCeti.AdelicPoints.AutomorphicData

open adelicSmoothFunctions (IsAutomorphicForm kFiniteFunctions kFiniteModule kFiniteAction
  leftInvariant mem_leftInvariant_iff)

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G]

local notation "I" => infinitePointsModel K G
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G
local notation "Φ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G
local notation "𝔾f" => FiniteAdelicPoints (𝓞 K) K G
local notation "K∞[" d "]" => Subgroup.pi Set.univ (AutomorphicData.compactSubgroup d)
-- the subgroup `N(𝔸) P(K)`, for the unipotent radical `N` of `P`
local notation "Γ[" P "]" => unipotentRadicalPointsOfInfinitePlacesFinite P ⊔
  Subgroup.map (Φ : _ →* _)
    (Subgroup.map (diagonal (𝓞 K) K G) (quotientPointsSubgroup G.obj P (CommAlgCat.of K K)))

/-- A function invariant under `P(K)` is invariant under the rational points of the unipotent
radical of every `Q ⊆ P`. -/
private theorem apply_diagonal_mul {P Q : HopfIdeal K G} (hPQ : P ≤ Q)
    {f : adelicSmoothFunctions I (∀ w, InfiniteLocalPoints K G w) 𝔾f}
    (hf : f ∈ leftInvariant I Γ[P]) :
    ∀ γ ∈ quotientPointsSubgroup G.obj Q.unipotentRadical (CommAlgCat.of K K), ∀ x,
      f.val (Φ (diagonal (𝓞 K) K G γ * x)) = f.val (Φ x) := by
  intro γ hγ x
  rw [map_mul]
  refine mem_leftInvariant_iff.mp hf _ (Subgroup.mem_sup_right ?_) _
  exact Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _
    (quotientPointsSubgroup_le_of_le _ (hPQ.trans Q.le_unipotentRadical) _ hγ))

variable (d : AutomorphicData K G)

/-- **The cusp forms along `P`**: the automorphic forms for the subgroup `N(𝔸_K) P(K)` of `G(𝔸_K)`,
where `N` is the unipotent radical of `P`, whose constant term along every parabolic subgroup `Q`
properly contained in `P` vanishes. In terms of defining Hopf ideals, `Q ⊊ P` is `P < Q`.

This is the usual space `A₀(N(𝔸_K) P(K) \ G(𝔸_K))` when `G` is connected and reductive and `P` is
parabolic. -/
def cuspFormsAlong (P : HopfIdeal K G) :
    Submodule ℂ (adelicSmoothFunctions I (∀ w, InfiniteLocalPoints K G w) 𝔾f) where
  carrier := {f | IsAutomorphicForm Γ[P] K∞[d] d.height f ∧
    ∀ Q : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj Q → P < Q →
      constantTerm (V := ℂ) Q (fun x ↦ f.val (Φ x)) = 0}
  zero_mem' := ⟨IsAutomorphicForm.zero, fun Q _ _ ↦ by
    simpa only [ZeroMemClass.coe_zero, Pi.zero_def] using constantTerm_zero Q⟩
  add_mem' {f f'} hf hf' := by
    refine ⟨IsAutomorphicForm.add hf.1 hf'.1 d.one_le_height, fun Q hQ hPQ ↦ ?_⟩
    have h := constantTerm_add Q
      ((adelicSmoothFunctions.continuous f).comp (map_continuous Φ))
      (apply_diagonal_mul hPQ.le hf.1.left)
      ((adelicSmoothFunctions.continuous f').comp (map_continuous Φ))
      (apply_diagonal_mul hPQ.le hf'.1.left)
    simp only [Function.comp_def, hf.2 Q hQ hPQ, hf'.2 Q hQ hPQ, add_zero] at h
    simpa only [Subalgebra.coe_add, Pi.add_def] using h
  smul_mem' c f hf := by
    refine ⟨IsAutomorphicForm.smul hf.1 c, fun Q hQ hPQ ↦ ?_⟩
    have h := constantTerm_smul Q c fun x ↦ f.val (Φ x)
    simpa only [hf.2 Q hQ hPQ, smul_zero, Subalgebra.coe_smul, Pi.smul_def] using h

variable {d} {P : HopfIdeal K G} {f : adelicSmoothFunctions (infinitePointsModel K G)
  (∀ w, InfiniteLocalPoints K G w) (FiniteAdelicPoints (𝓞 K) K G)}

/-- A cusp form along `P` is an automorphic form for `N(𝔸_K) P(K)` whose constant term along every
parabolic subgroup properly contained in `P` vanishes. -/
theorem mem_cuspFormsAlong :
    f ∈ d.cuspFormsAlong P ↔
      IsAutomorphicForm Γ[P] K∞[d] d.height f ∧
      ∀ Q : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj Q → P < Q →
        constantTerm (V := ℂ) Q (fun x ↦ f.val (Φ x)) = 0 :=
  (Iff.rfl)

/-- **The cusp forms along the whole group are the cusp forms**, if the unipotent radical of `G` is
trivial. For reductive `G` this holds by
`TauCeti.reductiveCommHopfAlgProperty.unipotentRadicalDefiningIdeal_eq_augmentation`. -/
theorem cuspFormsAlong_bot
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation K G) :
    d.cuspFormsAlong ⊥ = d.cuspForms := by
  ext f
  rw [mem_cuspFormsAlong, mem_cuspForms_iff_forall_isParabolic_constantTerm_eq_zero,
    unipotentRadicalPointsOfInfinitePlacesFinite_def, unipotentRadicalPoints_bot hG,
    Subgroup.map_bot, bot_sup_eq, quotientPointsSubgroup_bot, ← MonoidHom.range_eq_map,
    ← rationalSubgroupOfInfinitePlacesFinite_def]
  simp only [bot_lt_iff_ne_bot]

/-- **The constant term along `P` is a cusp form along `P`** exactly for those automorphic forms on
`G(K) \ G(𝔸_K)` whose constant terms along the parabolic subgroups properly contained in `P`
vanish. This is transitivity of constant terms. -/
theorem constantTerm_mem_cuspFormsAlong_iff {f : leftInvariant I Γ}
    (hf : IsAutomorphicForm Γ K∞[d] d.height f.val) :
    adelicSmoothFunctions.constantTerm I Γ (unipotentRadicalPointsOfInfinitePlacesFinite P) f ∈
        d.cuspFormsAlong P ↔
      ∀ Q : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj Q → P < Q →
        constantTerm (V := ℂ) Q (fun x ↦ f.val.val (Φ x)) = 0 := by
  have hinv := (forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff f.val.val).mp
    (mem_leftInvariant_iff.mp f.property)
  rw [mem_cuspFormsAlong, and_iff_right (isAutomorphicForm_constantTerm P hf)]
  refine forall₃_congr fun Q hQ hPQ ↦ ?_
  simp only [constantTerm_apply_infinitePlacesFiniteContinuousMulEquiv]
  have h := constantTerm_constantTerm_of_isParabolic hQ hPQ.le
    ((adelicSmoothFunctions.continuous f.val).comp (map_continuous Φ)) fun γ _ ↦ hinv γ
  rw [Function.comp_def] at h
  rw [h]

/-- **Right translation preserves the cusp forms along `P`**, for an infinite component which
normalises `K_∞ = ∏_w K_w`, for instance an element of `K_∞`, and an arbitrary finite component. -/
theorem rightTranslate_mem_cuspFormsAlong (hf : f ∈ d.cuspFormsAlong P)
    {a : ∀ w, InfiniteLocalPoints K G w} (ha : a ∈ Subgroup.normalizer K∞[d]) (t : 𝔾f) :
    adelicSmoothFunctions.rightTranslate I (∀ w, InfiniteLocalPoints K G w) 𝔾f (a, t) f ∈
      d.cuspFormsAlong P := by
  rw [mem_cuspFormsAlong] at hf ⊢
  refine ⟨hf.1.rightTranslate_mk_of_mem_normalizer (fun x ↦ zero_le_one.trans (d.one_le_height x))
    a ha t (by simpa only [coe_groupHeight] using
      d.groupHeight.hasModerateGrowth_self_comp_mul_right (a, t)), fun Q hQ hPQ ↦ ?_⟩
  obtain ⟨y, hy⟩ := EquivLike.surjective Φ (a, t)
  simp only [← hy, rightTranslate_infinitePlacesFiniteContinuousMulEquiv_apply]
  rw [constantTerm_comp_mul_right Q (fun x ↦ f.val (Φ x)) y, hf.2 Q hQ hPQ]
  exact funext fun x ↦ Pi.zero_apply _

/-! ### The joint module -/

variable {V : GKSubmodule (kFiniteModule (infinitePointsModel K G) (FiniteAdelicPoints (𝓞 K) K G)
    (Subgroup.subtype (Subgroup.pi Set.univ d.compactSubgroup)))}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule
    (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w)) W]
  [LieModule ℂ
    (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w)) W]
  {M : GKModule ((Lie.complexAd (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w)).comp
    (Subgroup.subtype (Subgroup.pi Set.univ d.compactSubgroup))) W}
  {B : M.CommutingAction (FiniteAdelicPoints (𝓞 K) K G)}

variable (d P) in
/-- The cusp forms along `P` as a joint module: the largest space of `K_∞`-finite functions that is
stable under the Lie algebra, `K_∞` and `G(𝔸_{K,f})` and consists of cusp forms along `P`. -/
def cuspFormsAlongModule : GKSubmodule (kFiniteModule I 𝔾f (Subgroup.subtype K∞[d])) :=
  adelicSmoothFunctions.induced (Subgroup.subtype K∞[d]) ContMDiffMonoidMorphism.id
    (ContinuousMonoidHom.id _) (d.cuspFormsAlong P)

variable (d P) in
/-- The joint module of cusp forms along `P` is the module induced from the space of cusp forms
along `P` for the identity maps of `∏_w G(K_w)` and `G(𝔸_{K,f})`. -/
theorem cuspFormsAlongModule_def :
    d.cuspFormsAlongModule P = adelicSmoothFunctions.induced (Subgroup.subtype K∞[d])
      ContMDiffMonoidMorphism.id (ContinuousMonoidHom.id _) (d.cuspFormsAlong P) :=
  (rfl)

variable (d P) in
/-- The joint module of cusp forms along `P` is stable under `G(𝔸_{K,f})`. -/
theorem isStable_cuspFormsAlongModule :
    (kFiniteAction I 𝔾f (Subgroup.subtype K∞[d])).IsStable (d.cuspFormsAlongModule P) :=
  adelicSmoothFunctions.isStable_induced _ _ _ _

/-- A space of functions stable under the Lie algebra and `K_∞` lies in the module of cusp forms
along `P` exactly when its members are cusp forms along `P`. Stability under `G(𝔸_{K,f})` is not
needed, because right translation preserves the cusp forms along `P`. -/
theorem le_cuspFormsAlongModule_iff
    {U : GKSubmodule (kFiniteModule I 𝔾f (Subgroup.subtype K∞[d]))} :
    U ≤ d.cuspFormsAlongModule P ↔ ∀ f ∈ U, f.val ∈ d.cuspFormsAlong P := by
  rw [cuspFormsAlongModule_def, adelicSmoothFunctions.le_induced_iff_of_forall_rightTranslate_mem]
  · simp only [adelicSmoothFunctions.comap_id, AlgHom.id_apply]
  · simp only [adelicSmoothFunctions.comap_id, AlgHom.id_apply]
    exact fun t f hf ↦ rightTranslate_mem_cuspFormsAlong hf (one_mem _) t

/-- A morphism of `(𝔤, K_∞)`-modules takes values in the module of cusp forms along `P` exactly when
its values are cusp forms along `P`. -/
theorem range_le_cuspFormsAlongModule_iff
    {F : M.Hom (kFiniteModule I 𝔾f (Subgroup.subtype K∞[d]))} :
    F.range ≤ d.cuspFormsAlongModule P ↔ ∀ w, (F w).val ∈ d.cuspFormsAlong P := by
  simp only [le_cuspFormsAlongModule_iff, GKModule.Hom.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- The members of the joint module are cusp forms along `P`. -/
theorem mem_cuspFormsAlong_of_mem_cuspFormsAlongModule
    {f : kFiniteFunctions I 𝔾f (Subgroup.subtype K∞[d])} (hf : f ∈ d.cuspFormsAlongModule P) :
    f.val ∈ d.cuspFormsAlong P :=
  (le_cuspFormsAlongModule_iff (U := d.cuspFormsAlongModule P)).mp le_rfl f hf

/-! ### Constituents -/

/-- The parabolic subgroups in `S`, with `P ≤ Q` if some rational conjugate of `P` is contained in
`Q`. -/
@[implicit_reducible]
private def conjugatePreorder (S : Set (HopfIdeal K G)) :
    Preorder {P : HopfIdeal K G // P ∈ S ∧ HopfIdeal.IsParabolic K G.obj P} where
  le P Q := ∃ g, Q.val ≤ P.val.conjugate g
  lt P Q := (∃ g, Q.val ≤ P.val.conjugate g) ∧ ¬∃ g, P.val ≤ Q.val.conjugate g
  le_refl P := ⟨1, (HopfIdeal.conjugate_one _).ge⟩
  le_trans P Q R := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨h * g, by
    rw [HopfIdeal.conjugate_mul]; exact hh.trans (HopfIdeal.conjugate_mono h hg)⟩

omit [NumberField K] [Algebra.Smooth K G] in
/-- If a parabolic subgroup `Q` is properly contained in `P`, its conjugates in `S` are smaller than
`P`. -/
private theorem conjugatePreorder_lt {S : Set (HopfIdeal K G)}
    {P : {P : HopfIdeal K G // P ∈ S ∧ HopfIdeal.IsParabolic K G.obj P}} {Q : HopfIdeal K G}
    (hPQ : P.val < Q) {g : WithConv (G →ₐ[K] K)} (hg : Q.conjugate g ∈ S)
    (hQ : HopfIdeal.IsParabolic K G.obj (Q.conjugate g)) :
    (conjugatePreorder S).lt ⟨Q.conjugate g, hg, hQ⟩ P := by
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing K G
  refine ⟨⟨g⁻¹, by simpa using hPQ.le⟩, fun ⟨h, hh⟩ ↦ hPQ.not_ge ?_⟩
  have hQP : Q ≤ P.val.conjugate (g⁻¹ * h) := by
    rw [HopfIdeal.conjugate_mul]
    exact (HopfIdeal.conjugate_le_iff_le_conjugate_inv _ _ _).mp hh
  exact hQP.trans_eq (HopfIdeal.le_conjugate_self_iff.mp (hPQ.le.trans hQP))

/-- **Constituents of automorphic forms occur in cusp forms along a parabolic subgroup.** Let the
unipotent radical of `G` be trivial, for instance `G` reductive, and let `S` be a finite set of
closed subgroups containing a conjugate under `G(K)` of every parabolic subgroup. Let `V` be a
jointly stable space of automorphic forms on `G(K) \ G(𝔸_K)`. Then every irreducible subquotient of
`V` is a subquotient of the cusp forms along some parabolic subgroup `P ∈ S`.

For reductive `G` such a set `S` exists by a theorem of Borel and Tits. If `P` is the whole group,
the subquotient occurs in the cusp forms, by `cuspFormsAlong_bot`. -/
theorem exists_isSubquotientOf_cuspFormsAlongModule
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation K G)
    {S : Set (HopfIdeal K G)} (hS : S.Finite)
    (hSP : ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → ∃ g, P.conjugate g ∈ S)
    (hV : (kFiniteAction I 𝔾f (Subgroup.subtype K∞[d])).IsStable V)
    (hVf : ∀ f ∈ V, IsAutomorphicForm Γ K∞[d] d.height f.val) (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf ((kFiniteAction I 𝔾f (Subgroup.subtype K∞[d])).submodule V hV)) :
    ∃ P ∈ S, HopfIdeal.IsParabolic K G.obj P ∧
      B.IsSubquotientOf ((kFiniteAction I 𝔾f (Subgroup.subtype K∞[d])).submodule
        (d.cuspFormsAlongModule P) (d.isStable_cuspFormsAlongModule P)) := by
  have hc (f : leftInvariant I Γ) : Continuous fun x ↦ f.val.val (Φ x) :=
    (adelicSmoothFunctions.continuous f.val).comp (map_continuous Φ)
  have hinv (f : leftInvariant I Γ) :=
    (forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff f.val.val).mp
      (mem_leftInvariant_iff.mp f.property)
  have hcoord (P : HopfIdeal K G) (f : leftInvariant I Γ) :=
    constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite_eq_zero_iff P
      (adelicSmoothFunctions.continuous f.val).borel_measurable
      fun γ hγ ↦ mem_leftInvariant_iff.mp f.property γ hγ.1
  have : Finite {P : HopfIdeal K G // P ∈ S ∧ HopfIdeal.IsParabolic K G.obj P} :=
    (hS.sep _).to_subtype
  let _ := conjugatePreorder S
  refine (adelicSmoothFunctions.exists_isSubquotientOf_induced
    (N := fun P : {P : HopfIdeal K G // P ∈ S ∧ HopfIdeal.IsParabolic K G.obj P} ↦
      unipotentRadicalPointsOfInfinitePlacesFinite P.val)
    (φ := fun _ ↦ ContMDiffMonoidMorphism.id) (ψ := fun _ ↦ ContinuousMonoidHom.id _)
    (Y := fun P ↦ d.cuspFormsAlong P.val) (fun f hf ↦ (hVf f hf).left) hV
    (fun P f hf hlt ↦ ?_) (fun f hf h0 ↦ ?_) hB h).elim
      fun P hP ↦ ⟨P.val, P.property.1, P.property.2, hP⟩
  · rw [adelicSmoothFunctions.comap_id, AlgHom.id_apply]
    let f' : leftInvariant I Γ := ⟨f.val, (hVf f hf).left⟩
    refine (constantTerm_mem_cuspFormsAlong_iff (f := f') (hVf f hf)).mpr fun Q hQ hPQ ↦ ?_
    obtain ⟨g, hg⟩ := hSP Q hQ
    exact (constantTerm_conjugate_eq_zero_iff Q (hc f').borel_measurable g (hinv f' g)
      fun δ _ ↦ hinv f' δ).mp
        ((hcoord _ f').mp (hlt _ (conjugatePreorder_lt hPQ hg (hQ.conjugate g))))
  · have hbot : HopfIdeal.IsParabolic K G.obj ⊥ :=
      (HopfIdeal.isParabolic_bot_iff G.obj).mpr
        ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)
    obtain ⟨g, hg⟩ := hSP ⊥ hbot
    rw [HopfIdeal.conjugate_bot] at hg
    have hf0 := (hcoord ⊥ ⟨f.val, (hVf f hf).left⟩).mp (h0 ⟨⊥, hg, hbot⟩)
    rw [constantTerm_bot hG] at hf0
    rw [Subtype.ext_iff, Subtype.ext_iff, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
    exact funext ((EquivLike.surjective Φ).forall.mpr (congrFun hf0))

/-- In the situation of `exists_isSubquotientOf_cuspFormsAlongModule`, an irreducible admissible
subquotient of a space of automorphic forms is an irreducible admissible subquotient of the cusp
forms along some parabolic subgroup `P ∈ S`. So every automorphic representation that occurs in `V`
occurs in the cusp forms along some `P`. -/
theorem exists_isIrreducibleAdmissibleSubquotientOf_cuspFormsAlongModule
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation K G)
    {S : Set (HopfIdeal K G)} (hS : S.Finite)
    (hSP : ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → ∃ g, P.conjugate g ∈ S)
    (hV : (kFiniteAction I 𝔾f (Subgroup.subtype K∞[d])).IsStable V)
    (hVf : ∀ f ∈ V, IsAutomorphicForm Γ K∞[d] d.height f.val)
    (h : B.IsIrreducibleAdmissibleSubquotientOf
      ((kFiniteAction I 𝔾f (Subgroup.subtype K∞[d])).submodule V hV)) :
    ∃ P ∈ S, HopfIdeal.IsParabolic K G.obj P ∧
      B.IsIrreducibleAdmissibleSubquotientOf
        ((kFiniteAction I 𝔾f (Subgroup.subtype K∞[d])).submodule
          (d.cuspFormsAlongModule P) (d.isStable_cuspFormsAlongModule P)) := by
  obtain ⟨P, hPS, hP, hPB⟩ := exists_isSubquotientOf_cuspFormsAlongModule hG hS hSP hV hVf
    h.isIrreducible h.isSubquotientOf
  exact ⟨P, hPS, hP, h.isIrreducible, h.isAdmissible, hPB⟩

end TauCeti.AdelicPoints.AutomorphicData
