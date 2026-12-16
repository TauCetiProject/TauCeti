/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.Algebra.Homology.DieudonneComplex.Verschiebung.Quotient
import TauCeti.Algebra.Category.ModuleCat.Tower.AddCommGroup

/-!
# The completion of a saturated Dieudonné complex

Let `M` be a saturated Dieudonné complex, with finite Verschiebung quotients
`W_r(M) = M / (im Vʳ + im d Vʳ)` and restrictions `R : W_{r+1}(M) ⟶ W_r(M)`. Its *completion* is
the inverse limit `W(M) = lim_r W_r(M)`, realised in each degree as the group of compatible
families `(x_r)_r`, `x_r ∈ W_r(M)ⁿ` with `R x_{r+1} = x_r`, and with the differential applied
componentwise.

The Frobenius `F : W_{r+1}(M) → W_r(M)` passes to the limit, `(F x)_r = F x_{r+1}`, and makes
`W(M)` a Dieudonné complex. The Verschiebung `V : W_r(M) → W_{r+1}(M)` passes to the limit as
well, `(V x)_{r+1} = V x_r` and `(V x)_0 = 0`, and satisfies `F V = V F = p`, `F d V = d` and
`V d = p d V` on `W(M)`. The canonical map `ρ_M : M ⟶ W(M)`, sending `x` to the family of its
classes, is a morphism of Dieudonné complexes, and the construction is functorial in morphisms
of saturated Dieudonné complexes.

Strict Dieudonné complexes are the saturated `M` for which `ρ_M` is an isomorphism. If `B` is a
`p`-torsion-free ring with a Frobenius lift, then the saturated de Rham–Witt complex of `B/pB` is
the completion of the saturation of the `p`-completed de Rham complex of `B` (Bhatt–Lurie–Mathew).

## Main definitions

* `TauCeti.DieudonneComplex.IsSaturated.completion`: the completion `W(M)`, a Dieudonné complex.
* `TauCeti.DieudonneComplex.IsSaturated.completionEval`: the projection
  `π_r : W(M) ⟶ W_r(M)`.
* `TauCeti.DieudonneComplex.IsSaturated.completionMk`: the element of `W(M)ⁿ` given by a
  compatible family `(x_r)_r`.
* `TauCeti.DieudonneComplex.IsSaturated.completionLift`: the cochain map into `W(M)` induced by
  a compatible family of cochain maps into the `W_r(M)`.
* `TauCeti.DieudonneComplex.IsSaturated.toCompletion`: the canonical morphism `ρ_M : M ⟶ W(M)`.
* `TauCeti.DieudonneComplex.IsSaturated.completionV`: the Verschiebung of `W(M)`.
* `TauCeti.DieudonneComplex.IsSaturated.completionMap`: the morphism `W(f) : W(M) ⟶ W(N)`
  induced by a morphism `f : M ⟶ N`.
* `TauCeti.DieudonneComplex.IsSaturated.completionCone`: the cone with vertex `W(M)` over the
  tower `(W_r(M))_r`, viewed as a functor `ℕᵒᵖ ⥤ CochainComplex AddCommGrpCat ℤ`.

## Main results

* `TauCeti.DieudonneComplex.IsSaturated.completion_ext`: elements of `W(M)ⁿ` are determined by
  their images in every `W_r(M)ⁿ`.
* `TauCeti.DieudonneComplex.IsSaturated.completionLift_comp_completionEval` and
  `TauCeti.DieudonneComplex.IsSaturated.completion_hom_ext`: the universal property of `W(M)`.
* `TauCeti.DieudonneComplex.IsSaturated.isLimitCompletionCone`: `W(M)` is the limit of the
  tower of finite quotients.
* `TauCeti.DieudonneComplex.IsSaturated.completionEval_f_completion_F_apply`:
  `π_r (F x) = F (π_{r+1} x)`.
* `TauCeti.DieudonneComplex.IsSaturated.completion_F_completionV_apply`,
  `TauCeti.DieudonneComplex.IsSaturated.completionV_completion_F_apply`,
  `TauCeti.DieudonneComplex.IsSaturated.completion_F_d_completionV_apply`,
  `TauCeti.DieudonneComplex.IsSaturated.completionV_d_apply`: `F V = V F = p`, `F d V = d` and
  `V d = p d V` on `W(M)`.
* `TauCeti.DieudonneComplex.IsSaturated.toCompletion_hom_comp_completionEval`:
  `π_r ∘ ρ_M` is the projection `M ⟶ W_r(M)`.
* `TauCeti.DieudonneComplex.IsSaturated.toCompletion_f_apply_eq_zero_iff`: the kernel of `ρ_M`
  in degree `n` is `⋂_r Nʳ Mⁿ`.
* `TauCeti.DieudonneComplex.IsSaturated.toCompletion_comp_completionMap`: `ρ` is natural.
* `TauCeti.DieudonneComplex.IsSaturated.isIso_completionMap`: `W` takes isomorphisms to
  isomorphisms.

## Implementation notes

In degree `n` the completion is the limit `TauCeti.CompactCoefficients.Tower.lim` of compatible
families of the tower of abelian groups `(W_r(M)ⁿ)_r`. Its differential is the map
`TauCeti.CompactCoefficients.Tower.Hom.limMap` induced by the levelwise differentials, and
its Frobenius and Verschiebung are built with `TauCeti.CompactCoefficients.Tower.limLift`. As
for Mathlib's `AdicCompletion`, the projections and the universal map are named
`completionEval` and `completionLift`. `isLimitCompletionCone` identifies the result with the
categorical limit of the tower of cochain complexes.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, Construction 2.5.1 and Remarks 2.5.2 and 2.5.3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

namespace DieudonneComplex

namespace IsSaturated

variable {p : ℕ} {M N K : DieudonneComplex.{u} p}
variable (hM : M.IsSaturated) (hN : N.IsSaturated) (hK : K.IsSaturated)

section Construction

include hM

/-- In degree `n`, the tower `⋯ → W_2(M)ⁿ → W_1(M)ⁿ → W_0(M)ⁿ` of abelian groups and
restrictions, whose limit of compatible families is the degree-`n` term of the completion. -/
private noncomputable abbrev towerAt (n : ℤ) : CompactCoefficients.Tower.{u} where
  obj r := (hM.verschiebungQuotient r).X n
  map r := ((hM.verschiebungQuotientRestriction r).f n).hom

/-- The `r`-th term of a compatible family in degree `n`. -/
private noncomputable def towerAtEval (n : ℤ) (r : ℕ) :
    (hM.towerAt n).lim →+ (hM.verschiebungQuotient r).X n :=
  (Pi.evalAddMonoidHom (hM.towerAt n).obj r).comp (hM.towerAt n).lim.subtype

@[simp]
private lemma towerAtEval_apply (n : ℤ) (r : ℕ) (x : (hM.towerAt n).lim) :
    hM.towerAtEval n r x = (x : ∀ s, (hM.towerAt n).obj s) r :=
  rfl

/-- Maps `f : W_{k+1}(M)ⁱ → W_{r+1}(M)ʲ` and `g : W_k(M)ⁱ → W_r(M)ʲ` with `R ∘ f = g ∘ R` agree on
the terms of a compatible family: `R (f x_{k+1}) = g x_k`. -/
private lemma restriction_towerAtEval_of_comm {i j : ℤ} {k r : ℕ}
    {f : (hM.verschiebungQuotient (k + 1)).X i ⟶ (hM.verschiebungQuotient (r + 1)).X j}
    {g : (hM.verschiebungQuotient k).X i ⟶ (hM.verschiebungQuotient r).X j}
    (h : f ≫ (hM.verschiebungQuotientRestriction r).f j =
      (hM.verschiebungQuotientRestriction k).f i ≫ g) (x : (hM.towerAt i).lim) :
    ((hM.verschiebungQuotientRestriction r).f j).hom (f.hom (hM.towerAtEval i (k + 1) x)) =
      g.hom (hM.towerAtEval i k x) :=
  (ConcreteCategory.congr_hom h (hM.towerAtEval i (k + 1) x)).trans
    (congrArg g.hom ((hM.towerAt i).mem_lim.1 x.property k))

/-- The completion `W(M) = lim_r W_r(M)` of a saturated Dieudonné complex: in degree `n` the
group of compatible families `(x_r)_r` with `x_r ∈ W_r(M)ⁿ`, with the componentwise differential
and the Frobenius `(F x)_r = F x_{r+1}`. -/
noncomputable def completion : DieudonneComplex.{u} p where
  -- The fields below receive elements of `X i` as compatible families `(hM.towerAt i).lim`,
  -- which is what `X i` is by this very definition.
  X n := AddCommGrpCat.of (hM.towerAt n).lim
  d i j := AddCommGrpCat.ofHom <| CompactCoefficients.Tower.Hom.limMap
    { app r := ((hM.verschiebungQuotient r).d i j).hom
      comm r := ConcreteCategory.congr_hom ((hM.verschiebungQuotientRestriction r).comm i j) }
  shape i j h := AddCommGrpCat.ext fun (x : (hM.towerAt i).lim) ↦
    (hM.towerAt j).lim_ext fun r ↦ by simp [(hM.verschiebungQuotient r).shape i j h]
  d_comp_d' i j k _ _ := AddCommGrpCat.ext fun (x : (hM.towerAt i).lim) ↦
    (hM.towerAt k).lim_ext fun r ↦ by simp
  F n := AddCommGrpCat.ofHom <| (hM.towerAt n).limLift
    (fun r ↦ (hM.verschiebungQuotientF r n).hom.comp (hM.towerAtEval n (r + 1)))
    fun r ↦ hM.restriction_towerAtEval_of_comm
      (hM.verschiebungQuotientF_comp_verschiebungQuotientRestriction r n)
  d_F n (x : (hM.towerAt n).lim) := (hM.towerAt (n + 1)).lim_ext fun r ↦ by
    simpa using hM.verschiebungQuotient_d_verschiebungQuotientF_apply r (i := n) (j := n + 1)
      ((x : ∀ s, (hM.towerAt n).obj s) (r + 1))

/-- The degree-`n` term of `W(M)` is the group `(hM.towerAt n).lim` of compatible families. The
element-level API of `W(M)` below goes through this identification, so that only it and
`completionEval_f_apply` rely on how `AddCommGrpCat.of` unfolds. -/
private noncomputable def completionXEquiv (n : ℤ) : hM.completion.X n ≃+ (hM.towerAt n).lim :=
  AddEquiv.refl _

private lemma towerAtEval_completion_d_apply (r : ℕ) {i j : ℤ} (x : (hM.towerAt i).lim) :
    hM.towerAtEval j r ((hM.completion.d i j).hom x) =
      ((hM.verschiebungQuotient r).d i j).hom (hM.towerAtEval i r x) :=
  (congrFun (CompactCoefficients.Tower.Hom.coe_limMap_apply _ x) r).trans
    (CompactCoefficients.Tower.Hom.onProduct_apply _ _ r)

private lemma towerAtEval_completion_F_apply (r : ℕ) {n : ℤ} (x : (hM.towerAt n).lim) :
    hM.towerAtEval n r ((hM.completion.F n).hom x) =
      (hM.verschiebungQuotientF r n).hom (hM.towerAtEval n (r + 1) x) :=
  (hM.towerAt _).coe_limLift_apply _ _ x r

/-- The projection `π_r : W(M) ⟶ W_r(M)`, taking a compatible family to its `r`-th term. -/
noncomputable def completionEval (r : ℕ) :
    hM.completion.toCochainComplex ⟶ hM.verschiebungQuotient r where
  f n := AddCommGrpCat.ofHom (hM.towerAtEval n r)
  comm' _ _ _ := AddCommGrpCat.ext fun x ↦ (hM.towerAtEval_completion_d_apply r x).symm

/-- `π_r x` is the `r`-th term of the compatible family underlying `x`. -/
private lemma completionEval_f_apply (r : ℕ) {n : ℤ} (x : hM.completion.X n) :
    ((hM.completionEval r).f n).hom x = hM.towerAtEval n r (hM.completionXEquiv n x) :=
  rfl

/-- `R (π_{r+1} x) = π_r x`, on elements. -/
@[simp]
lemma verschiebungQuotientRestriction_f_completionEval_f_apply (r : ℕ) {n : ℤ}
    (x : hM.completion.X n) :
    ((hM.verschiebungQuotientRestriction r).f n).hom (((hM.completionEval (r + 1)).f n).hom x) =
      ((hM.completionEval r).f n).hom x := by
  simpa [completionEval_f_apply] using
    (hM.towerAt n).mem_lim.1 (hM.completionXEquiv n x).property r

/-- `R ∘ π_{r+1} = π_r`. -/
@[reassoc (attr := simp)]
lemma completionEval_comp_verschiebungQuotientRestriction (r : ℕ) :
    hM.completionEval (r + 1) ≫ hM.verschiebungQuotientRestriction r = hM.completionEval r := by
  ext n x
  exact hM.verschiebungQuotientRestriction_f_completionEval_f_apply r x

/-- The differential of `W(M)` is computed levelwise: `π_r (d x) = d (π_r x)`. -/
@[simp]
lemma completionEval_f_completion_d_apply (r : ℕ) {i j : ℤ} (x : hM.completion.X i) :
    ((hM.completionEval r).f j).hom ((hM.completion.d i j).hom x) =
      ((hM.verschiebungQuotient r).d i j).hom (((hM.completionEval r).f i).hom x) :=
  hM.towerAtEval_completion_d_apply r x

/-- Two elements of `W(M)ⁿ` with the same image in every `W_r(M)ⁿ` are equal. -/
lemma completion_ext {n : ℤ} {x y : hM.completion.X n}
    (h : ∀ r, ((hM.completionEval r).f n).hom x = ((hM.completionEval r).f n).hom y) : x = y :=
  (hM.completionXEquiv n).injective <| (hM.towerAt n).lim_ext fun r ↦ by
    simpa [completionEval_f_apply] using h r

/-- Two elements of `W(M)ⁿ` are equal iff their images in every `W_r(M)ⁿ` are. -/
lemma completion_ext_iff {n : ℤ} {x y : hM.completion.X n} :
    x = y ↔ ∀ r, ((hM.completionEval r).f n).hom x = ((hM.completionEval r).f n).hom y :=
  ⟨fun h _ ↦ h ▸ rfl, hM.completion_ext⟩

/-- The element of `W(M)ⁿ` given by a compatible family `(x_r)_r`, `x_r ∈ W_r(M)ⁿ` with
`R x_{r+1} = x_r`. -/
noncomputable def completionMk (n : ℤ) (x : ∀ r, (hM.verschiebungQuotient r).X n)
    (hx : ∀ r, ((hM.verschiebungQuotientRestriction r).f n).hom (x (r + 1)) = x r) :
    hM.completion.X n :=
  (hM.completionXEquiv n).symm ⟨x, (hM.towerAt n).mem_lim.2 hx⟩

/-- `π_r (completionMk n x hx) = x_r`. -/
@[simp]
lemma completionEval_f_completionMk (r : ℕ) {n : ℤ} (x : ∀ r, (hM.verschiebungQuotient r).X n)
    (hx : ∀ r, ((hM.verschiebungQuotientRestriction r).f n).hom (x (r + 1)) = x r) :
    ((hM.completionEval r).f n).hom (hM.completionMk n x hx) = x r := by
  simp [completionMk, completionEval_f_apply]

/-- Every element of `W(M)ⁿ` is the compatible family of its images `π_r y`. -/
@[simp]
lemma completionMk_completionEval {n : ℤ} (y : hM.completion.X n) :
    hM.completionMk n (fun r ↦ ((hM.completionEval r).f n).hom y)
      (fun r ↦ hM.verschiebungQuotientRestriction_f_completionEval_f_apply r y) = y :=
  hM.completion_ext fun r ↦ hM.completionEval_f_completionMk r _ _

/-- Cochain maps into `W(M)` are determined by their composites with every projection
`π_r : W(M) ⟶ W_r(M)`. -/
lemma completion_hom_ext {L : CochainComplex AddCommGrpCat.{u} ℤ}
    {φ ψ : L ⟶ hM.completion.toCochainComplex}
    (h : ∀ r, φ ≫ hM.completionEval r = ψ ≫ hM.completionEval r) : φ = ψ := by
  ext n x
  exact hM.completion_ext fun r ↦
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (h r) n) x

/-- The Frobenius of `W(M)` is computed levelwise: `π_r (F x) = F (π_{r+1} x)`. -/
@[simp]
lemma completionEval_f_completion_F_apply (r : ℕ) {n : ℤ} (x : hM.completion.X n) :
    ((hM.completionEval r).f n).hom ((hM.completion.F n).hom x) =
      (hM.verschiebungQuotientF r n).hom (((hM.completionEval (r + 1)).f n).hom x) :=
  hM.towerAtEval_completion_F_apply r x

/-- The Frobenius of `W(M)` is computed levelwise: `π_r ∘ F = F ∘ π_{r+1}`. -/
@[reassoc]
lemma completion_F_comp_completionEval_f (r : ℕ) (n : ℤ) :
    hM.completion.F n ≫ (hM.completionEval r).f n =
      (hM.completionEval (r + 1)).f n ≫ hM.verschiebungQuotientF r n :=
  AddCommGrpCat.ext fun x ↦ hM.completionEval_f_completion_F_apply r x

end Construction

section Lift

include hM

/-- The degree-`n` component of `completionLift`. -/
private noncomputable def completionLiftAux {L : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : ∀ r, L ⟶ hM.verschiebungQuotient r)
    (hg : ∀ r, g (r + 1) ≫ hM.verschiebungQuotientRestriction r = g r) (n : ℤ) :
    L.X n ⟶ hM.completion.X n :=
  AddCommGrpCat.ofHom <| (hM.towerAt n).limLift (fun r ↦ ((g r).f n).hom)
    fun r x ↦ ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hg r) n) x

private lemma completionEval_f_completionLiftAux_apply {L : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : ∀ r, L ⟶ hM.verschiebungQuotient r)
    (hg : ∀ r, g (r + 1) ≫ hM.verschiebungQuotientRestriction r = g r) (r : ℕ) {n : ℤ}
    (x : L.X n) :
    ((hM.completionEval r).f n).hom ((hM.completionLiftAux g hg n).hom x) = ((g r).f n).hom x :=
  (hM.towerAt _).coe_limLift_apply _ _ x r

/-- The cochain map `L ⟶ W(M)` induced by cochain maps `g_r : L ⟶ W_r(M)` with
`R ∘ g_{r+1} = g_r`. -/
noncomputable def completionLift {L : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : ∀ r, L ⟶ hM.verschiebungQuotient r)
    (hg : ∀ r, g (r + 1) ≫ hM.verschiebungQuotientRestriction r = g r) :
    L ⟶ hM.completion.toCochainComplex where
  f := hM.completionLiftAux g hg
  comm' i j _ := AddCommGrpCat.ext fun x ↦ hM.completion_ext fun r ↦ by
    simpa [completionEval_f_completionLiftAux_apply, -HomologicalComplex.Hom.comm] using
      ConcreteCategory.congr_hom ((g r).comm i j) x

/-- `π_r (completionLift g x) = g_r x`, on elements. -/
@[simp]
lemma completionEval_f_completionLift_f_apply {L : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : ∀ r, L ⟶ hM.verschiebungQuotient r)
    (hg : ∀ r, g (r + 1) ≫ hM.verschiebungQuotientRestriction r = g r) (r : ℕ) {n : ℤ}
    (x : L.X n) :
    ((hM.completionEval r).f n).hom (((hM.completionLift g hg).f n).hom x) = ((g r).f n).hom x :=
  hM.completionEval_f_completionLiftAux_apply g hg r x

/-- `π_r ∘ completionLift g = g_r`. -/
@[reassoc (attr := simp)]
lemma completionLift_comp_completionEval {L : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : ∀ r, L ⟶ hM.verschiebungQuotient r)
    (hg : ∀ r, g (r + 1) ≫ hM.verschiebungQuotientRestriction r = g r) (r : ℕ) :
    hM.completionLift g hg ≫ hM.completionEval r = g r := by
  ext n x
  exact hM.completionEval_f_completionLift_f_apply g hg r x

/-- A cochain map into `W(M)` is the lift of its composites with the projections. -/
lemma eq_completionLift {L : CochainComplex AddCommGrpCat.{u} ℤ}
    (g : ∀ r, L ⟶ hM.verschiebungQuotient r)
    (hg : ∀ r, g (r + 1) ≫ hM.verschiebungQuotientRestriction r = g r)
    (φ : L ⟶ hM.completion.toCochainComplex) (hφ : ∀ r, φ ≫ hM.completionEval r = g r) :
    φ = hM.completionLift g hg :=
  hM.completion_hom_ext fun r ↦ by simp [hφ]

end Lift

section Limit

/-- The cone over the tower of finite quotients with vertex `W(M)` and legs the projections
`π_r`. -/
@[expose, simps pt]
noncomputable def completionCone :
    Cone (Functor.ofOpSequence hM.verschiebungQuotientRestriction) where
  pt := hM.completion.toCochainComplex
  π := NatTrans.ofOpSequence (fun r ↦ hM.completionEval r) fun r ↦ by
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans
      (hM.completionEval_comp_verschiebungQuotientRestriction r).symm

@[simp]
lemma completionCone_π_app (r : ℕᵒᵖ) :
    hM.completionCone.π.app r = hM.completionEval r.unop :=
  rfl

/-- `W(M)` is the limit of the tower `(W_r(M))_r`. -/
noncomputable def isLimitCompletionCone : IsLimit hM.completionCone where
  lift s := hM.completionLift (fun r ↦ s.π.app (Opposite.op r)) fun r ↦ by
    have := (s.π.naturality (homOfLE (Nat.le_add_right r 1)).op).symm
    simp only [Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ] at this
    exact this
  fac s r := hM.completionLift_comp_completionEval _ _ r.unop
  uniq s φ hφ := hM.completion_hom_ext fun r ↦
    (hφ (Opposite.op r)).trans
      (hM.completionLift_comp_completionEval (fun r ↦ s.π.app (Opposite.op r)) _ r).symm

end Limit

section ToCompletion

include hM

/-- The canonical morphism `ρ_M : M ⟶ W(M)`, sending `x` to the family of its classes in the
finite quotients `W_r(M)`. -/
noncomputable def toCompletion : M ⟶ hM.completion where
  hom := hM.completionLift hM.toVerschiebungQuotient
    hM.toVerschiebungQuotient_comp_verschiebungQuotientRestriction
  comm_F n := by
    ext x
    exact hM.completion_ext fun r ↦ by simp

/-- `π_r ∘ ρ_M` is the projection `M ⟶ W_r(M)`. -/
@[reassoc (attr := simp)]
lemma toCompletion_hom_comp_completionEval (r : ℕ) :
    hM.toCompletion.hom ≫ hM.completionEval r = hM.toVerschiebungQuotient r :=
  hM.completionLift_comp_completionEval _ _ r

/-- `π_r (ρ_M x)` is the class of `x` in `W_r(M)`. -/
@[simp]
lemma completionEval_f_toCompletion_f_apply (r : ℕ) {n : ℤ} (x : M.X n) :
    ((hM.completionEval r).f n).hom ((hM.toCompletion.hom.f n).hom x) =
      ((hM.toVerschiebungQuotient r).f n).hom x :=
  hM.completionEval_f_completionLift_f_apply _ _ r x

/-- The kernel of `ρ_M` in degree `n` is `⋂_r Nʳ Mⁿ`. -/
lemma toCompletion_f_apply_eq_zero_iff {n : ℤ} {x : M.X n} :
    (hM.toCompletion.hom.f n).hom x = 0 ↔ ∀ r, x ∈ hM.verschiebungFiltration r n := by
  simp [hM.completion_ext_iff]

/-- The projection `π_r : W(M)ⁿ → W_r(M)ⁿ` is surjective. -/
lemma completionEval_f_surjective (r : ℕ) (n : ℤ) :
    Function.Surjective ((hM.completionEval r).f n).hom := fun y ↦ by
  obtain ⟨x, rfl⟩ := hM.toVerschiebungQuotient_f_surjective r n y
  exact ⟨_, hM.completionEval_f_toCompletion_f_apply r x⟩

end ToCompletion

section Verschiebung

include hM

/-- The Verschiebung `V : W(M)ⁿ → W(M)ⁿ`, given by `(V x)_{r+1} = V x_r` and `(V x)_0 = 0`. -/
noncomputable def completionV (n : ℤ) : hM.completion.X n ⟶ hM.completion.X n :=
  AddCommGrpCat.ofHom <| (hM.towerAt n).limLift
    (fun
      | 0 => 0
      | r + 1 => (hM.verschiebungQuotientV r n).hom.comp (hM.towerAtEval n r))
    fun r x ↦ by
      cases r with
      | zero => exact Subsingleton.elim _ _
      | succ r =>
        exact hM.restriction_towerAtEval_of_comm
          (hM.verschiebungQuotientV_comp_verschiebungQuotientRestriction r n) x

/-- The Verschiebung of `W(M)` is computed levelwise: `π_{r+1} (V x) = V (π_r x)`. -/
@[simp]
lemma completionEval_f_completionV_apply (r : ℕ) {n : ℤ} (x : hM.completion.X n) :
    ((hM.completionEval (r + 1)).f n).hom ((hM.completionV n).hom x) =
      (hM.verschiebungQuotientV r n).hom (((hM.completionEval r).f n).hom x) :=
  (hM.towerAt _).coe_limLift_apply _ _ x (r + 1)

/-- `F V = p` on `W(M)`. -/
@[simp]
lemma completion_F_completionV_apply {n : ℤ} (x : hM.completion.X n) :
    (hM.completion.F n).hom ((hM.completionV n).hom x) = p • x :=
  hM.completion_ext fun r ↦ by simp

/-- `V F = p` on `W(M)`. -/
@[simp]
lemma completionV_completion_F_apply {n : ℤ} (x : hM.completion.X n) :
    (hM.completionV n).hom ((hM.completion.F n).hom x) = p • x :=
  hM.completion_ext fun r ↦ by
    cases r with
    | zero => exact Subsingleton.elim _ _
    | succ r => simp

/-- `F d V = d` on `W(M)`, for the differential between any two degrees. -/
@[simp]
lemma completion_F_d_completionV_apply {i j : ℤ} (x : hM.completion.X i) :
    (hM.completion.F j).hom ((hM.completion.d i j).hom ((hM.completionV i).hom x)) =
      (hM.completion.d i j).hom x :=
  hM.completion_ext fun r ↦ by simp

/-- `V d = p d V` on `W(M)`, for the differential between any two degrees. -/
lemma completionV_d_apply {i j : ℤ} (x : hM.completion.X i) :
    (hM.completionV j).hom ((hM.completion.d i j).hom x) =
      p • (hM.completion.d i j).hom ((hM.completionV i).hom x) :=
  hM.completion_ext fun r ↦ by
    cases r with
    | zero => exact Subsingleton.elim _ _
    | succ r =>
      simp [verschiebungQuotientV_verschiebungQuotient_d_apply]

end Verschiebung

section Functoriality

include hM hN

/-- The morphism `W(f) : W(M) ⟶ W(N)` induced by a morphism `f : M ⟶ N` of saturated
Dieudonné complexes, applying `W_r(f)` to each term of a compatible family. -/
noncomputable def completionMap (f : M ⟶ N) : hM.completion ⟶ hN.completion where
  hom := hN.completionLift (fun r ↦ hM.completionEval r ≫ hM.verschiebungQuotientMap hN f r)
    fun r ↦ by
      rw [Category.assoc, verschiebungQuotientMap_comp_verschiebungQuotientRestriction,
        completionEval_comp_verschiebungQuotientRestriction_assoc]
  comm_F n := by
    ext x
    exact hN.completion_ext fun r ↦ by
      simpa using ConcreteCategory.congr_hom
        (hM.verschiebungQuotientMap_f_comp_verschiebungQuotientF hN f r n).symm
        (((hM.completionEval (r + 1)).f n).hom x)

/-- `π_r ∘ W(f) = W_r(f) ∘ π_r`. -/
@[reassoc (attr := simp)]
lemma completionMap_hom_comp_completionEval (f : M ⟶ N) (r : ℕ) :
    (hM.completionMap hN f).hom ≫ hN.completionEval r =
      hM.completionEval r ≫ hM.verschiebungQuotientMap hN f r :=
  hN.completionLift_comp_completionEval _ _ r

/-- `π_r (W(f) x) = W_r(f) (π_r x)`, on elements. -/
@[simp]
lemma completionEval_f_completionMap_f_apply (f : M ⟶ N) (r : ℕ) {n : ℤ}
    (x : hM.completion.X n) :
    ((hN.completionEval r).f n).hom (((hM.completionMap hN f).hom.f n).hom x) =
      ((hM.verschiebungQuotientMap hN f r).f n).hom (((hM.completionEval r).f n).hom x) :=
  hN.completionEval_f_completionLift_f_apply _ _ r x

omit hN in
@[simp]
lemma completionMap_id : hM.completionMap hM (𝟙 M) = 𝟙 _ :=
  hom_ext <| hM.completion_hom_ext fun r ↦ by simp

include hK in
@[simp, reassoc]
lemma completionMap_comp (f : M ⟶ N) (g : N ⟶ K) :
    hM.completionMap hK (f ≫ g) = hM.completionMap hN f ≫ hN.completionMap hK g :=
  hom_ext <| hK.completion_hom_ext fun r ↦ by simp [hM.verschiebungQuotientMap_comp hN hK]

/-- `W` takes isomorphisms to isomorphisms: `W(f)` is an isomorphism whenever `f` is. -/
instance isIso_completionMap (f : M ⟶ N) [IsIso f] : IsIso (hM.completionMap hN f) :=
  ⟨hN.completionMap hM (inv f),
    by rw [← completionMap_comp, IsIso.hom_inv_id, completionMap_id],
    by rw [← completionMap_comp, IsIso.inv_hom_id, completionMap_id]⟩

/-- `ρ` is natural: `W(f) ∘ ρ_M = ρ_N ∘ f`. -/
@[reassoc (attr := simp)]
lemma toCompletion_comp_completionMap (f : M ⟶ N) :
    hM.toCompletion ≫ hM.completionMap hN f = f ≫ hN.toCompletion :=
  hom_ext <| hN.completion_hom_ext fun r ↦ by simp

/-- `W(f)` commutes with the Verschiebung. -/
lemma completionMap_f_completionV_apply (f : M ⟶ N) {n : ℤ} (x : hM.completion.X n) :
    ((hM.completionMap hN f).hom.f n).hom ((hM.completionV n).hom x) =
      (hN.completionV n).hom (((hM.completionMap hN f).hom.f n).hom x) :=
  hN.completion_ext fun r ↦ by
    cases r with
    | zero => exact Subsingleton.elim _ _
    | succ r =>
      simpa using ConcreteCategory.congr_hom
        (hM.verschiebungQuotientMap_f_comp_verschiebungQuotientV hN f r n).symm
        (((hM.completionEval r).f n).hom x)

end Functoriality

end IsSaturated

end DieudonneComplex

end TauCeti
