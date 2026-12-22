/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.Pullback
import Mathlib.Algebra.FiveLemma
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens

/-!
# Excision for cohomology with supports on a scheme

Let `X` be a scheme, `M` a sheaf of `𝒪_X`-modules and `Z` a closed subset. For opens `W' ≤ W` there
is a restriction map `H^q_Z(W, M) ⟶ H^q_Z(W', M)`, linear over the ring `Γ(X, 𝒪_X)` of global
functions, natural in `M` and compatible with the long exact sequences of supports. *Excision* says
that cohomology with supports in `Z` only depends on a neighbourhood of `Z`: when `Z ∩ W ⊆ W'`, this
restriction map is an isomorphism (`Scheme.Modules.cohomologyWithSupportExcisionLinearEquiv`).

The group `H^q_Z(V, M)` of an open `V` is defined on `X`. It is also the group attached to the
scheme `V` with the restricted sheaf `M|_V` and the closed subset `Z ∩ V`: more generally, for an
open immersion `j : Y ⟶ X`, pullback is an isomorphism
`H^q_Z(W, M) ⟶ H^q_{j⁻¹ Z}(j⁻¹ W, j^* M)` as soon as `Z ∩ W` lies in the image of `j`
(`Scheme.Hom.cohomologyWithSupportPullback_bijective_of_le_opensRange_sup_compl`). For `W = X` and
`Z ⊆ V` open this is the excision isomorphism `H^q_Z(X, M) ≃ H^q_Z(V, M|_V)`
(`Scheme.Hom.cohomologyWithSupportExcisionEquiv`). When `W` itself lies in the image of `j` it
follows from the case of cohomology without supports
(`Scheme.Hom.cohomologyOnPullback_bijective_of_le_opensRange`) by the five lemma for the long exact
sequences of supports, and the general case reduces to this one by restricting to the part of `W` in
the image of `j`. No hypothesis on `X` or `M` is needed.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportRestrict`: the restriction map
  `H^q_Z(W, M) →ₗ H^q_Z(W', M)` for `W' ≤ W`, compatible with the long exact sequences of supports
  by `Scheme.Modules.cohomologyWithSupportToCohomologyOn_cohomologyWithSupportRestrict` and
  `Scheme.Modules.cohomologyWithSupportRestrict_cohomologyWithSupportδ`;
* `AlgebraicGeometry.Scheme.Modules.cohomologyWithSupportExcisionLinearEquiv`: excision
  `H^q_Z(W, M) ≃ₗ H^q_Z(W', M)` when `Z ∩ W ⊆ W'`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullback_bijective_of_le_opensRange_sup_compl`:
  pullback of cohomology with supports along an open immersion is bijective when `Z ∩ W` lies in its
  image;
* `AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportExcisionEquiv`: excision
  `H^q_Z(X, M) ≃+ H^q_{j⁻¹ Z}(Y, j^* M)` for an open immersion `j` whose image contains `Z`.

## References

* [Stacks Project, Tag 0A39](https://stacks.math.columbia.edu/tag/0A39)
* [Stacks Project, Tag 0G6Y](https://stacks.math.columbia.edu/tag/0G6Y)
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (Z : Closeds X) {W'' W' W : X.Opens}

/-- The restriction map `H^q_Z(W, M) ⟶ H^q_Z(W', M)` of cohomology with supports in `Z` to a smaller
open `W' ≤ W`, as a linear map over global functions. -/
def cohomologyWithSupportRestrict (h : W' ≤ W) (q : ℕ) :
    M.cohomologyWithSupport Z W q →ₗ[Γ(X, ⊤)] M.cohomologyWithSupport Z W' q where
  toFun := ((toSheaf X).obj M).supportedHRestrict Z h q
  map_add' := map_add _
  map_smul' r x := by
    rw [RingHom.id_apply, cohomologyWithSupport_smul_def, cohomologyWithSupport_smul_def,
      Sheaf.supportedHRestrict_comp]

/-- Restriction of cohomology with supports is that of the underlying abelian sheaf. -/
lemma cohomologyWithSupportRestrict_apply (h : W' ≤ W) (q : ℕ)
    (x : M.cohomologyWithSupport Z W q) :
    M.cohomologyWithSupportRestrict Z h q x = ((toSheaf X).obj M).supportedHRestrict Z h q x :=
  (rfl)

@[simp]
lemma cohomologyWithSupportRestrict_self (q : ℕ) :
    M.cohomologyWithSupportRestrict Z (le_refl W) q = LinearMap.id :=
  LinearMap.ext fun x ↦ Sheaf.supportedHRestrict_self _ Z W x

@[simp]
lemma cohomologyWithSupportRestrict_cohomologyWithSupportRestrict (h' : W'' ≤ W') (h : W' ≤ W)
    (q : ℕ) (x : M.cohomologyWithSupport Z W q) :
    M.cohomologyWithSupportRestrict Z h' q (M.cohomologyWithSupportRestrict Z h q x) =
      M.cohomologyWithSupportRestrict Z (h'.trans h) q x :=
  Sheaf.supportedHRestrict_supportedHRestrict _ Z h' h x

/-- Restriction of cohomology with supports is natural in the coefficient sheaf. -/
lemma cohomologyWithSupportRestrict_cohomologyWithSupportMap {M N : X.Modules} (φ : M ⟶ N)
    (h : W' ≤ W) (q : ℕ) (x : M.cohomologyWithSupport Z W q) :
    N.cohomologyWithSupportRestrict Z h q (cohomologyWithSupportMap Z W φ q x) =
      cohomologyWithSupportMap Z W' φ q (M.cohomologyWithSupportRestrict Z h q x) := by
  rw [cohomologyWithSupportMap_apply, cohomologyWithSupportMap_apply,
    cohomologyWithSupportRestrict_apply, cohomologyWithSupportRestrict_apply,
    Sheaf.supportedHRestrict_comp]

/-- Forgetting the support commutes with restriction to a smaller open. -/
lemma cohomologyWithSupportToCohomologyOn_cohomologyWithSupportRestrict (h : W' ≤ W) (q : ℕ)
    (x : M.cohomologyWithSupport Z W q) :
    M.cohomologyWithSupportToCohomologyOn Z W' q (M.cohomologyWithSupportRestrict Z h q x) =
      cohomologyOnResLinear M q h (M.cohomologyWithSupportToCohomologyOn Z W q x) := by
  rw [cohomologyOnResLinear_apply, cohomologyWithSupportToCohomologyOn_apply,
    cohomologyWithSupportToCohomologyOn_apply, cohomologyWithSupportRestrict_apply,
    Sheaf.supportedHRestrict_apply]
  exact Sheaf.relativeH'.toH'_map _ (Z.complInclusion W) (Z.complInclusion W')
    (homOfLE (inf_le_inf_right Z.compl h)) (homOfLE h) rfl x

/-- The connecting maps `H^q(W ∖ Z, M) ⟶ H^{q+1}_Z(W, M)` of the long exact sequences of supports
commute with restriction to a smaller open. -/
lemma cohomologyWithSupportRestrict_cohomologyWithSupportδ (h : W' ≤ W) {q₀ q₁ : ℕ}
    (hq : 1 + q₀ = q₁) (x : cohomologyOn M q₀ (W ⊓ Z.compl)) :
    M.cohomologyWithSupportRestrict Z h q₁ (M.cohomologyWithSupportδ Z W hq x) =
      M.cohomologyWithSupportδ Z W' hq
        (cohomologyOnResLinear M q₀ (inf_le_inf_right Z.compl h) x) := by
  rw [cohomologyWithSupportδ_apply, cohomologyWithSupportδ_apply,
    cohomologyWithSupportRestrict_apply, Sheaf.supportedHRestrict_apply,
    cohomologyOnResLinear_apply]
  exact Sheaf.relativeH'.map_δ _ (Z.complInclusion W) (Z.complInclusion W')
    (homOfLE (inf_le_inf_right Z.compl h)) (homOfLE h) rfl hq x

/-- **Excision** for cohomology with supports: if `W' ≤ W` and `Z ∩ W ⊆ W'` (that is,
`W ≤ W' ⊔ (X ∖ Z)`), restriction is an isomorphism `H^q_Z(W, M) ≃ₗ H^q_Z(W', M)` over global
functions. For `W = X` and an open `V` containing `Z` it is `H^q_Z(X, M) ≃ₗ H^q_Z(V, M)`. -/
def cohomologyWithSupportExcisionLinearEquiv (h : W' ≤ W) (hW : W ≤ W' ⊔ Z.compl) (q : ℕ) :
    M.cohomologyWithSupport Z W q ≃ₗ[Γ(X, ⊤)] M.cohomologyWithSupport Z W' q :=
  LinearEquiv.ofBijective (M.cohomologyWithSupportRestrict Z h q) <| by
    have he : ⇑(M.cohomologyWithSupportRestrict Z h q) =
        ⇑(((toSheaf X).obj M).supportedHExcisionEquiv Z h hW q) :=
      funext fun x ↦ (M.cohomologyWithSupportRestrict_apply Z h q x).trans
        (Sheaf.supportedHExcisionEquiv_apply _ Z h hW x).symm
    rw [he]
    exact (((toSheaf X).obj M).supportedHExcisionEquiv Z h hW q).bijective

@[simp]
lemma cohomologyWithSupportExcisionLinearEquiv_apply (h : W' ≤ W) (hW : W ≤ W' ⊔ Z.compl) (q : ℕ)
    (x : M.cohomologyWithSupport Z W q) :
    M.cohomologyWithSupportExcisionLinearEquiv Z h hW q x =
      M.cohomologyWithSupportRestrict Z h q x :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The pullback on cohomology with supports commutes with restriction to smaller opens. -/
lemma cohomologyWithSupportPullback_cohomologyWithSupportRestrict (g : Y ⟶ X) (M : X.Modules)
    (Z : Closeds X) {W' W : X.Opens} (h : W' ≤ W) (q : ℕ) (x : M.cohomologyWithSupport Z W q) :
    g.cohomologyWithSupportPullback M Z W' q (M.cohomologyWithSupportRestrict Z h q x) =
      ((Scheme.Modules.pullback g).obj M).cohomologyWithSupportRestrict (Z.preimage g.continuous)
        (g.preimage_mono h) q (g.cohomologyWithSupportPullback M Z W q x) := by
  rw [cohomologyWithSupportPullback_apply, cohomologyWithSupportPullback_apply,
    cohomologyWithSupportRestrict_apply, cohomologyWithSupportRestrict_apply,
    Sheaf.supportedHRestrict_comp, Sheaf.supportedHRestrict_apply, Sheaf.supportedHRestrict_apply,
    Sheaf.relativeH'.pullback_map, Sheaf.relativeH'.map_pullback]
  -- both sides pull back along a square of inclusions of opens, which agree in a thin category
  rfl

variable (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (Z : Closeds X) {W : X.Opens}

/-- Pullback along an open immersion is bijective on the cohomology with supports of any open in its
image. -/
private theorem cohomologyWithSupportPullback_bijective_of_le_opensRange (hW : W ≤ j.opensRange)
    (q : ℕ) : Function.Bijective (j.cohomologyWithSupportPullback M Z W q) := by
  let N := (Scheme.Modules.pullback j).obj M
  let Z' := Z.preimage j.continuous
  have hU : W ⊓ Z.compl ≤ j.opensRange := inf_le_left.trans hW
  have hpW (q : ℕ) := j.cohomologyOnPullback_bijective_of_le_opensRange M q hW
  have hpU (q : ℕ) := j.cohomologyOnPullback_bijective_of_le_opensRange M q hU
  -- the maps of the two long exact sequences of supports, and the pullbacks between them; the open
  -- `j⁻¹ W ∖ j⁻¹ Z` is written as `j⁻¹ (W ∖ Z)`, as in the target of `pU`
  let f (q : ℕ) := (M.cohomologyWithSupportToCohomologyOn Z W q).toAddMonoidHom
  let g (q : ℕ) := (N.cohomologyWithSupportToCohomologyOn Z' (j ⁻¹ᵁ W) q).toAddMonoidHom
  let r (q : ℕ) := (cohomologyOnResLinear M q (inf_le_left : W ⊓ Z.compl ≤ W)).toAddMonoidHom
  let s (q : ℕ) := (cohomologyOnResLinear N q
    (j.preimage_mono (inf_le_left : W ⊓ Z.compl ≤ W))).toAddMonoidHom
  let pW (q : ℕ) := (j.cohomologyOnPullback M q W).hom
  let pU (q : ℕ) := (j.cohomologyOnPullback M q (W ⊓ Z.compl)).hom
  have hf (q : ℕ) : (g q).comp (j.cohomologyWithSupportPullback M Z W q) = (pW q).comp (f q) :=
    AddMonoidHom.ext (j.cohomologyWithSupportToCohomologyOn_cohomologyWithSupportPullback M Z W q)
  have hr (q : ℕ) : (s q).comp (pW q) = (pU q).comp (r q) := AddMonoidHom.ext fun x ↦ by
    have hx := ConcreteCategory.congr_hom
      (j.cohomologyOnRes_comp_cohomologyOnPullback M q (inf_le_left : W ⊓ Z.compl ≤ W)) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hx
    exact (cohomologyOnResLinear_apply N q _ _).trans
      (hx.symm.trans (congrArg (pU q) (cohomologyOnResLinear_apply M q _ x).symm))
  have hM (q : ℕ) : Function.Exact (f q) (r q) :=
    M.exact_cohomologyWithSupportToCohomologyOn_cohomologyOnResLinear Z W q
  have hN (q : ℕ) : Function.Exact (g q) (s q) :=
    N.exact_cohomologyWithSupportToCohomologyOn_cohomologyOnResLinear Z' (j ⁻¹ᵁ W) q
  cases q with
  | zero =>
    exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact (f 0) (r 0) (g 0) (s 0)
      _ (pW 0) (pU 0) (hf 0) (hr 0) (hM 0) (hN 0) (hpW 0) (hpU 0).1
      (M.cohomologyWithSupportToCohomologyOn_zero_injective Z W)
      (N.cohomologyWithSupportToCohomologyOn_zero_injective Z' (j ⁻¹ᵁ W))
  | succ q =>
    have h : 1 + q = q + 1 := add_comm 1 q
    let d := (M.cohomologyWithSupportδ Z W h).toAddMonoidHom
    let d' : cohomologyOn N q (j ⁻¹ᵁ (W ⊓ Z.compl)) →+
        N.cohomologyWithSupport Z' (j ⁻¹ᵁ W) (q + 1) :=
      (N.cohomologyWithSupportδ Z' (j ⁻¹ᵁ W) h).toAddMonoidHom
    have hd : d'.comp (pU q) = (j.cohomologyWithSupportPullback M Z W (q + 1)).comp d :=
      AddMonoidHom.ext fun x ↦
        (j.cohomologyWithSupportPullback_cohomologyWithSupportδ M Z W h x).symm
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (r q) d (f (q + 1)) (r (q + 1)) (s q) d' (g (q + 1)) (s (q + 1))
      (pW q) (pU q) _ (pW (q + 1)) (pU (q + 1)) (hr q) hd (hf (q + 1)) (hr (q + 1))
      (M.exact_cohomologyOnResLinear_cohomologyWithSupportδ Z W h)
      (M.exact_cohomologyWithSupportδ_cohomologyWithSupportToCohomologyOn Z W h) (hM (q + 1))
      (N.exact_cohomologyOnResLinear_cohomologyWithSupportδ Z' (j ⁻¹ᵁ W) h)
      (N.exact_cohomologyWithSupportδ_cohomologyWithSupportToCohomologyOn Z' (j ⁻¹ᵁ W) h)
      (hN (q + 1)) (hpW q).2 (hpU q) (hpW (q + 1)) (hpU (q + 1)).1

/-- **Excision along an open immersion.** Pullback along an open immersion `j : Y ⟶ X` is bijective
on cohomology with supports in `Z` of any open `W` such that `Z ∩ W` lies in the image of `j`. -/
theorem cohomologyWithSupportPullback_bijective_of_le_opensRange_sup_compl
    (hW : W ≤ j.opensRange ⊔ Z.compl) (q : ℕ) :
    Function.Bijective (j.cohomologyWithSupportPullback M Z W q) := by
  let N := (Scheme.Modules.pullback j).obj M
  let W' := W ⊓ j.opensRange
  have hW' : W ≤ W' ⊔ Z.compl := (le_inf le_rfl hW).trans (by
    rw [inf_sup_left]
    exact sup_le_sup_left inf_le_right _)
  have hpre : j ⁻¹ᵁ W ≤ j ⁻¹ᵁ W' := fun y hy ↦ ⟨hy, y, rfl⟩
  -- restrict to the part of `W` in the image of `j`, which changes neither side
  have hr := (M.cohomologyWithSupportExcisionLinearEquiv Z inf_le_left hW' q).bijective
  have hr' := (N.cohomologyWithSupportExcisionLinearEquiv (Z.preimage j.continuous)
    (j.preimage_mono (inf_le_left : W' ≤ W)) (hpre.trans le_sup_left) q).bijective
  refine (Function.Bijective.of_comp_iff' hr' _).1 ?_
  convert (j.cohomologyWithSupportPullback_bijective_of_le_opensRange M Z
    (inf_le_right : W' ≤ j.opensRange) q).comp hr using 1
  ext x
  exact (j.cohomologyWithSupportPullback_cohomologyWithSupportRestrict M Z inf_le_left q x).symm

/-- **Excision** for an open immersion `j : Y ⟶ X` whose image contains `Z`: pullback is an
isomorphism `H^q_Z(X, M) ≃+ H^q_{j⁻¹ Z}(Y, j^* M)`. For the inclusion of an open `V` containing `Z`
this is `H^q_Z(X, M) ≃+ H^q_Z(V, M|_V)`. It is semilinear over global functions by
`AlgebraicGeometry.Scheme.Hom.cohomologyWithSupportPullback_smul`. -/
def cohomologyWithSupportExcisionEquiv (hZ : (Z : Set X) ⊆ j.opensRange) (q : ℕ) :
    M.cohomologyWithSupport Z ⊤ q ≃+
      ((Scheme.Modules.pullback j).obj M).cohomologyWithSupport (Z.preimage j.continuous) ⊤ q :=
  AddEquiv.ofBijective (j.cohomologyWithSupportPullback M Z ⊤ q)
    (j.cohomologyWithSupportPullback_bijective_of_le_opensRange_sup_compl M Z
      (fun x _ ↦ (em (x ∈ Z)).imp (fun h ↦ hZ h) id) q)

@[simp]
lemma cohomologyWithSupportExcisionEquiv_apply (hZ : (Z : Set X) ⊆ j.opensRange) (q : ℕ)
    (x : M.cohomologyWithSupport Z ⊤ q) :
    j.cohomologyWithSupportExcisionEquiv M Z hZ q x = j.cohomologyWithSupportPullback M Z ⊤ q x :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
