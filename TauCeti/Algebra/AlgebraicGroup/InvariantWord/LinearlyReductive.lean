/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
import TauCeti.Algebra.Category.CommAlgCat.HasColimits
import TauCeti.Algebra.Coalgebra.Comodule.Cointegral
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cointegral
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing

/-!
# The invariant word algebra of a linearly reductive group

Let `G` be an affine group with coordinate ring `H` over a commutative ring `k`, let an abstract
group `Q` act on `G`, and let `q : Γ →* Q` be a homomorphism from a finitely generated group. The
comparison `TauCeti.InvariantWordAlgebra.cocycleComparison` goes from the invariant word algebra of
`Γ` to the algebra of the natural functions on the crossed cocycles of `Γ` with values in `G` that
are invariant under gauge transformations. This file proves that the comparison is an isomorphism if
`H` has a left cointegral with value `1` at the unit. Over a field this is the condition that `G` is
linearly reductive.

Choose a surjection `μ : F_n → Γ`. The crossed cocycles of `F_n` are represented by a ring `D`, and
those of `Γ` by the quotient of `D` by the ideal of the relations: the coordinates of the universal
cocycle at each element of the kernel of `μ` are the coordinates of the unit. The invariant
functions on the crossed cocycles of `F_n` are the coinvariants of `D` for the gauge coaction. The
proof averages an element `d` of `D` with the cointegral: the average is the component of the
coaction of `d` that the cointegral selects, and it is a coinvariant.

* An invariant function on the crossed cocycles of `Γ` lifts to an element of `D`. The average of
  the lift is invariant and is also a lift. So the comparison is surjective.
* An element of the word algebra comes from an invariant function `F` on the crossed cocycles of
  `F_n`. If its image is zero, then the element of `D` that gives `F` is in the ideal of the
  relations. For each element `d` of this ideal, the class of the average of `d` is zero, because
  the two sides of a relation are pullbacks of one element along two homomorphisms `F_{n + 1} → F_n`
  that agree after `μ`. So the comparison is injective.

## Main results

* `TauCeti.InvariantWordAlgebra.cocycleComparison_bijective_of_isLeftCointegral`: the comparison is
  bijective if the coordinate ring has a left cointegral with value `1` at the unit.
* `TauCeti.InvariantWordAlgebra.equivOfIsLeftCointegral`: under the same condition, the comparison
  as an isomorphism of algebras.
* `TauCeti.InvariantWordAlgebra.cocycleComparison_bijective_of_isLinearlyReductive`: the comparison
  is bijective for a linearly reductive group over a field.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

open CategoryTheory TensorProduct WithConv
open TauCeti.crossedCocycleFunctor (comapHom comapHom_comp_comapHom comapHom_comp_homEquiv_symm
  comapHom_corepresentableByRelatorQuotient comapHom_hom_homEquiv_id_apply comapHom_id
  corepresentableByRelatorQuotient gaugeAction gaugeAction_coactAlgHom_comp homEquiv_comapHom_apply
  map_comapHom_homEquiv_id_apply relatorIdeal relatorIdeal_pointsFunctor)

universe u v w a

namespace TauCeti.InvariantWordAlgebra

noncomputable section

section Cointegral

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q) {n : ℕ}

section Coordinates

variable {Δ : Type*} [Group Δ] {η : Δ →* Q} {D : CommAlgCat.{a} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η) fun ⦃_ _⦄ b δ g ↦ hφ b (η δ) g).CorepresentableBy D)

/-- The change of coefficients of crossed cocycles. -/
private def change {R S : CommAlgCat.{a} k} (b : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)) :
    CrossedCocycle ((φ S).comp η) :=
  c.map ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b).hom fun δ g ↦ hφ b (η δ) g

private theorem change_apply {R S : CommAlgCat.{a} k} (b : R ⟶ S)
    (c : CrossedCocycle ((φ R).comp η)) (δ : Δ) :
    change φ hφ b c δ = (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (c δ) :=
  CrossedCocycle.map_apply _ _ _ _

private theorem val_change
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η)
    {R S : CommAlgCat.{a} k} (b : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)) :
    b.hom (F.val R c) = F.val S (change φ hφ b c) := by
  unfold change
  exact (mem_cocycleInvariants.mp F.property).1 b c

/-- The morphism that classifies a crossed cocycle. -/
private def classify {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η)) : D ⟶ R :=
  E.homEquiv.symm c

private theorem classify_eq {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η)) :
    classify φ hφ E c = E.homEquiv.symm c :=
  rfl

/-- The universal crossed cocycle. -/
private def universal : CrossedCocycle ((φ D).comp η) :=
  E.homEquiv (𝟙 D)

private theorem universal_eq :
    universal φ hφ E = (E.homEquiv (𝟙 D) : CrossedCocycle ((φ D).comp η)) :=
  rfl

private theorem homEquiv_eq_change {R : CommAlgCat.{a} k} (g : D ⟶ R) :
    E.homEquiv g = change φ hφ g (universal φ hφ E) := by
  unfold change universal
  exact (E.homEquiv_eq g).trans (crossedCocycleFunctor_map_eq_map _ _ _ g _)

private theorem change_universal {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η)) :
    change φ hφ (classify φ hφ E c) (universal φ hφ E) = c := by
  unfold classify
  exact (homEquiv_eq_change φ hφ E _).symm.trans (E.homEquiv.apply_symm_apply c)

/-- The coordinate `h` of the universal crossed cocycle at `δ`. -/
private def coordinate (δ : Δ) (h : H) : D :=
  WithConv.ofConv (universal φ hφ E δ) h

private theorem coordinate_eq (δ : Δ) (h : H) :
    coordinate φ hφ E δ h = WithConv.ofConv (A := H →ₐ[k] D)
      (DFunLike.coe (F := CrossedCocycle ((φ D).comp η)) (E.homEquiv (𝟙 D)) δ) h :=
  rfl

/-- The gauge action on the ring that represents the crossed cocycles. -/
private abbrev gauge : ComoduleAlgebra.NaturalAction k H D :=
  gaugeAction (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _) η E

variable {l : Module.Dual k H} (hl : IsLeftCointegral l)

/-- The average of an element of the representing ring for a left cointegral `l`: the component of
its gauge coaction that `l` selects, as an invariant function on the crossed cocycles. -/
private def averageInvariant :
    D →ₗ[k] cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η :=
  letI := (gauge φ hφ E).toComoduleAlgebra
  (cocycleInvariantsEquiv (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _)
      (fun _ ↦ Function.surjective_id) η E).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (ComoduleAlgebra.coinvariants k H D).toSubmodule
      (Comodule.coactComponent l) fun d ↦
        ComoduleAlgebra.mem_coinvariants_iff_mem_fixedSubcomodule.mpr
          (hl.coactComponent_mem_fixedSubcomodule d)

private theorem averageInvariant_val (d : D) (R : CommAlgCat.{a} k)
    (c : CrossedCocycle ((φ R).comp η)) :
    letI := (gauge φ hφ E).toComoduleAlgebra
    (averageInvariant φ hφ E hl d).val R c =
      (classify φ hφ E c).hom (Comodule.coactComponent (C := H) l d) := by
  rw [classify_eq]
  exact cocycleInvariantsEquiv_symm_apply _ φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) η E R c _

private theorem averageInvariant_eq_self (hl1 : l 1 = 1)
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η) :
    averageInvariant φ hφ E hl (F.val D (universal φ hφ E)) = F := by
  let := (gauge φ hφ E).toComoduleAlgebra
  have ha : F.val D (universal φ hφ E) ∈ ComoduleAlgebra.coinvariants k H D := by
    have h := (cocycleInvariantsEquiv _ φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) η E F).property
    rw [universal_eq]
    rwa [coe_cocycleInvariantsEquiv_apply] at h
  have hfix : Comodule.coactComponent (C := H) l (F.val D (universal φ hφ E)) =
      F.val D (universal φ hφ E) :=
    (hl.isProj_coactComponent hl1 D).map_id _
      (ComoduleAlgebra.mem_coinvariants_iff_mem_fixedSubcomodule.mp ha)
  refine Subtype.ext (funext fun R ↦ funext fun c ↦ ?_)
  rw [averageInvariant_val, hfix, val_change φ hφ F, change_universal]

end Coordinates

section Restriction

variable {Δ Δ' : Type*} [Group Δ] [Group Δ'] {η : Δ →* Q} {η' : Δ' →* Q} {D D' : CommAlgCat.{a} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η) fun ⦃_ _⦄ b δ g ↦ hφ b (η δ) g).CorepresentableBy D)
  (E' : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η') fun ⦃_ _⦄ b δ g ↦ hφ b (η' δ) g).CorepresentableBy D')
  (f : Δ →* Δ') (hf : η'.comp f = η)

variable {l : Module.Dual k H} (hl : IsLeftCointegral l)

/-- The average commutes with the pullback along the restriction of crossed cocycles. -/
private theorem cocycleInvariantsMap_averageInvariant (d : D) :
    cocycleInvariantsMap (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ f hf
      (averageInvariant φ hφ E hl d) =
      averageInvariant φ hφ E' hl
        ((comapHom E E' f fun _ ↦ by rw [MonoidHom.comp_assoc, hf]).hom d) := by
  have hα (R : CommAlgCat.{a} k) : ((φ R).comp η').comp f = (φ R).comp η := by
    rw [MonoidHom.comp_assoc, hf]
  let := (gauge φ hφ E).toComoduleAlgebra
  let := (gauge φ hφ E').toComoduleAlgebra
  let r : D →ₐ[k] D' := (comapHom E E' f hα).hom
  have hr (a : D) : Comodule.coact (R := k) (C := H) (r a) =
      Algebra.TensorProduct.map r (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a) := by
    rw [ComoduleAlgebra.NaturalAction.coact_toComoduleAlgebra,
      ComoduleAlgebra.NaturalAction.coact_toComoduleAlgebra]
    exact AlgHom.congr_fun (gaugeAction_coactAlgHom_comp _ φ hφ E E'
      (homEquiv_comapHom_apply E E' f hα) (𝟙 _) (DFunLike.congr_fun hf)) a
  have hm : r (Comodule.coactComponent (C := H) l d) =
      Comodule.coactComponent (C := H) l (r d) := by
    have h := (ComoduleAlgebra.toComoduleHom r hr).map_coactComponent l d
    rwa [ComoduleAlgebra.toComoduleHom_apply, ComoduleAlgebra.toComoduleHom_apply] at h
  refine Subtype.ext (funext fun R ↦ funext fun c ↦ ?_)
  have hc : comapHom E E' f hα ≫ classify φ hφ E' c =
      classify φ hφ E (c.comapOfEq f (hα R)) := by
    rw [classify_eq, classify_eq]
    exact comapHom_comp_homEquiv_symm E E' f _ c
  rw [cocycleInvariantsMap_apply_eq _ φ hφ f hf _ c (c.comapOfEq f (hα R))
    (c.comapOfEq_apply f _), averageInvariant_val, averageInvariant_val, ← hc, CommAlgCat.hom_comp,
    AlgHom.comp_apply]
  exact congrArg (classify φ hφ E' c).hom hm

end Restriction

section Surjection

-- The ring `D` corepresents crossed cocycles for the actions `(φ R).comp (q.comp μ)`. The
-- declaration `corepresentableByRelatorQuotient` expects the actions `((φ R).comp q).comp μ`. The
-- two families agree by `MonoidHom.comp_assoc`, which holds by `rfl`. The declaration
-- `quotientCorepresentableBy` applies to `E` through this equality.
variable {μ : FreeGroup (Fin n) →* Γ} {D : CommAlgCat.{a} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp (q.comp μ)) fun ⦃_ _⦄ b δ g ↦ hφ b (q (μ δ)) g).CorepresentableBy D)
  {l : Module.Dual k H} (hl : IsLeftCointegral l)

/-- The ideal of the relations: the coordinates of the universal crossed cocycle at the elements of
the kernel of `μ` are the coordinates of the unit. -/
private abbrev relations : Ideal D :=
  relatorIdeal (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp (q.comp μ))
    (fun ⦃_ _⦄ b δ x ↦ hφ b (q (μ δ)) x) (HopfAlgebra.pointsCorepresentableBy H) E μ.ker

/-- The quotient of `D` by the ideal of the relations represents the crossed cocycles of `Γ`. -/
private def quotientCorepresentableBy (hμ : Function.Surjective μ) :
    (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp q)
      fun ⦃_ _⦄ b γ g ↦ hφ b (q γ) g).CorepresentableBy (.of k (D ⧸ relations φ hφ q E)) :=
  corepresentableByRelatorQuotient _ (fun R ↦ (φ R).comp q) (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x)
    (HopfAlgebra.pointsCorepresentableBy H) hμ E (Subgroup.normalClosure_eq_self μ.ker).symm

private theorem comapHom_quotientCorepresentableBy (hμ : Function.Surjective μ) :
    comapHom E (quotientCorepresentableBy φ hφ q E hμ) μ (fun _ ↦ rfl) =
      CommAlgCat.quotientMk (relations φ hφ q E) :=
  comapHom_corepresentableByRelatorQuotient _ (fun R ↦ (φ R).comp q)
    (fun ⦃_ _⦄ b γ x ↦ hφ b (q γ) x) (HopfAlgebra.pointsCorepresentableBy H) hμ E
    (Subgroup.normalClosure_eq_self μ.ker).symm

/-- The class in the invariant word algebra of the average of an element of `D`. -/
private def averageClass :
    D →ₗ[k] InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q :=
  (ιCocycle _ φ hφ q μ).toLinearMap ∘ₗ averageInvariant φ hφ E hl

private theorem averageClass_apply (d : D) :
    averageClass φ hφ q E hl d = ιCocycle _ φ hφ q μ (averageInvariant φ hφ E hl d) :=
  (rfl)

/-- The class of the average of `d` times a coordinate at `δ ∈ ker μ` is the class for `δ = 1`. -/
private theorem averageClass_mul_coordinate (d : D) (h : H) {δ : FreeGroup (Fin n)}
    (hδ : μ δ = 1) :
    averageClass φ hφ q E hl (d * coordinate φ hφ E δ h) =
      averageClass φ hφ q E hl (d * coordinate φ hφ E 1 h) := by
  let w (γ : FreeGroup (Fin n)) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
    FreeGroup.lift (Fin.snoc FreeGroup.of γ)
  let i : FreeGroup (Fin n) →* FreeGroup (Fin (n + 1)) :=
    FreeGroup.map Fin.castSucc
  let ν := μ.comp (w 1)
  have hwi (γ) : (w γ).comp i = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j ↦ by simp [w, i]
  have : Small.{a} k := small_of_injective (Bialgebra.algebraMap_injective (R := k) H)
  have E' := crossedCocycleFunctor.corepresentableBySigma
    (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp (q.comp ν))
    (fun ⦃_ _⦄ b δ g ↦ hφ b _ g) (HopfAlgebra.pointsCorepresentableBy H)
  have hi : (q.comp ν).comp i = q.comp μ := by
    simp only [ν, MonoidHom.comp_assoc, hwi, MonoidHom.comp_id]
  let s := comapHom E E' i fun _ ↦ by rw [MonoidHom.comp_assoc, hi]
  -- Both sides come from one element `x` for the free group on `n + 1` letters.
  let x := s.hom d * coordinate φ hφ E' (FreeGroup.of (Fin.last n)) h
  have key (γ : FreeGroup (Fin n)) (hw : μ.comp (w γ) = ν) :
      averageClass φ hφ q E hl (d * coordinate φ hφ E γ h) =
        ιCocycle _ φ hφ q ν (averageInvariant φ hφ E' hl x) := by
    have hr : (q.comp μ).comp (w γ) = q.comp ν := by rw [MonoidHom.comp_assoc, hw]
    have hα (R : CommAlgCat.{a} k) :
        ((φ R).comp (q.comp μ)).comp (w γ) = (φ R).comp (q.comp ν) := by
      rw [MonoidHom.comp_assoc, hr]
    have hsr : s ≫ comapHom E' E (w γ) hα = 𝟙 D := by
      simp only [s, comapHom_comp_comapHom, hwi, comapHom_id]
    have hx : (comapHom E' E (w γ) hα).hom x = d * coordinate φ hφ E γ h := by
      rw [map_mul]
      refine congrArg₂ (· * ·) (congrArg (fun p : D ⟶ D ↦ p.hom d) hsr) ?_
      refine (comapHom_hom_homEquiv_id_apply E' E (w γ) _ _ h).trans ?_
      have hlast : w γ (FreeGroup.of (Fin.last n)) = γ := by simp [w]
      exact congrArg (fun δ ↦ coordinate φ hφ E δ h) hlast
    rw [← hx, averageClass_apply, ← cocycleInvariantsMap_averageInvariant]
    exact ιCocycle_cocycleInvariantsMap _ φ hφ q _ hw _
  have hw : μ.comp (w δ) = ν := by
    refine FreeGroup.ext_hom _ _ fun j ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [ν, w, hδ]
    · simp [ν, w]
  rw [key δ hw, key 1 rfl]

private theorem averageClass_eq_zero {d : D} (hd : d ∈ relations φ hφ q E) :
    averageClass φ hφ q E hl d = 0 := by
  suffices h : ∀ d' : D, averageClass φ hφ q E hl (d' * d) = 0 by simpa using h 1
  replace hd := (relatorIdeal_pointsFunctor (μ.ker : Set (FreeGroup (Fin n))) _ _ E
    (Algebra.adjoin_univ k H)).le hd
  induction hd using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => intro d'; rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => intro d'; rw [smul_eq_mul, ← mul_assoc, hx]
  | mem x hx =>
    obtain ⟨δ, hδ, h, -, rfl⟩ := hx
    intro d'
    have h1 : coordinate φ hφ E 1 h = algebraMap k D (Coalgebra.counit h) := by
      rw [coordinate, CrossedCocycle.apply_one]
      exact AlgHom.convOne_apply h
    rw [← coordinate_eq φ hφ E, mul_sub, map_sub, sub_eq_zero, ← h1]
    exact averageClass_mul_coordinate φ hφ q E hl d' h (MonoidHom.mem_ker.mp hδ)

include hl E in
private theorem injective_of_surjective (hμ : Function.Surjective μ) (hl1 : l 1 = 1) :
    Function.Injective (cocycleComparison _ φ hφ q) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨F, rfl⟩ := ιCocycle_surjective _ φ hφ q hμ x
  rw [cocycleComparison_ιCocycle] at hx
  let I := relations φ hφ q E
  let Eq' := quotientCorepresentableBy φ hφ q E hμ
  let p : D ⟶ .of k (D ⧸ I) := CommAlgCat.quotientMk (R := k) (A := D) I
  have hp : comapHom E Eq' μ (fun _ ↦ rfl) = p := comapHom_quotientCorepresentableBy φ hφ q E hμ
  have hc (δ) : universal φ hφ Eq' (μ δ) = change φ hφ p (universal φ hφ E) δ := by
    rw [change_apply, ← hp, universal_eq, universal_eq]
    exact (map_comapHom_homEquiv_id_apply E Eq' μ _ δ).symm
  have h0 : F.val D (universal φ hφ E) ∈ I := by
    have h : Ideal.Quotient.mk I (F.val D (universal φ hφ E)) = 0 := by
      refine (CommAlgCat.quotientMk_apply (R := k) (A := D) I _).symm.trans ?_
      refine (val_change φ hφ F p (universal φ hφ E)).trans ?_
      refine (cocycleInvariantsMap_apply_eq _ φ hφ μ rfl F (universal φ hφ Eq') _
        fun δ ↦ (hc δ).symm).symm.trans ?_
      rw [hx, ZeroMemClass.coe_zero, Pi.zero_apply, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  have h1 := averageClass_eq_zero φ hφ q E hl h0
  rwa [averageClass_apply, averageInvariant_eq_self φ hφ E hl hl1 F] at h1

include hl E in
private theorem surjective_of_surjective (hμ : Function.Surjective μ) (hl1 : l 1 = 1) :
    Function.Surjective (cocycleComparison _ φ hφ q) := by
  intro F
  let Eq' := quotientCorepresentableBy φ hφ q E hμ
  obtain ⟨d, hd⟩ : ∃ d, Ideal.Quotient.mk (relations φ hφ q E) d = F.val _ (universal φ hφ Eq') :=
    Ideal.Quotient.mk_surjective _
  refine ⟨averageClass φ hφ q E hl d, ?_⟩
  rw [averageClass_apply, cocycleComparison_ιCocycle,
    cocycleInvariantsMap_averageInvariant φ hφ E Eq' μ rfl hl d,
    comapHom_quotientCorepresentableBy, CommAlgCat.quotientMk_apply]
  exact (congrArg (averageInvariant φ hφ Eq' hl) hd).trans
    (averageInvariant_eq_self φ hφ Eq' hl hl1 F)

end Surjection

end Cointegral

public section

section Bijective

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] [Group.FG Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q)

/-- **The invariant word algebra as an algebra of invariants.** Let the coordinate ring `H` of an
affine group have a left cointegral with value `1` at the unit, and let `Γ` be a finitely generated
group. Then the comparison from the invariant word algebra of `Γ` to the algebra of the invariant
functions on the crossed cocycles of `Γ` is bijective. -/
theorem cocycleComparison_bijective_of_isLeftCointegral {l : Module.Dual k H}
    (hl : IsLeftCointegral l) (hl1 : l 1 = 1) :
    Function.Bijective
      (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) := by
  obtain ⟨I, _, μ, hμ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG Γ›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hμ' : Function.Surjective (μ.comp (FreeGroup.freeGroupCongr e).symm.toMonoidHom) :=
    hμ.comp (FreeGroup.freeGroupCongr e).symm.surjective
  have : Small.{a} k := small_of_injective (Bialgebra.algebraMap_injective (R := k) H)
  have E := crossedCocycleFunctor.corepresentableBySigma
    (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp (q.comp (μ.comp
      (FreeGroup.freeGroupCongr e).symm.toMonoidHom))) (fun ⦃_ _⦄ b δ g ↦ hφ b _ g)
    (HopfAlgebra.pointsCorepresentableBy H)
  exact ⟨injective_of_surjective φ hφ q E hl hμ' hl1, surjective_of_surjective φ hφ q E hl hμ' hl1⟩

variable {l : Module.Dual k H} (hl : IsLeftCointegral l) (hl1 : l 1 = 1)

/-- If the coordinate ring has a left cointegral with value `1` at the unit, then the comparison
from the invariant word algebra of a finitely generated group `Γ` to the algebra of the invariant
functions on the crossed cocycles of `Γ` is an isomorphism. -/
def equivOfIsLeftCointegral :
    InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q ≃ₐ[k]
      cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q :=
  .ofBijective (cocycleComparison _ φ hφ q)
    (cocycleComparison_bijective_of_isLeftCointegral φ hφ q hl hl1)

/-- The isomorphism for a left cointegral is the comparison. -/
@[simp]
theorem equivOfIsLeftCointegral_apply
    (x : InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) :
    equivOfIsLeftCointegral φ hφ q hl hl1 x = cocycleComparison _ φ hφ q x :=
  (rfl)

/-- The isomorphism for a left cointegral, as a homomorphism of algebras, is the comparison. -/
@[simp]
theorem toAlgHom_equivOfIsLeftCointegral :
    (equivOfIsLeftCointegral φ hφ q hl hl1).toAlgHom = cocycleComparison _ φ hφ q :=
  AlgHom.ext fun x ↦ equivOfIsLeftCointegral_apply φ hφ q hl hl1 x

/-- The inverse of the isomorphism for a left cointegral undoes the comparison. -/
@[simp]
theorem equivOfIsLeftCointegral_symm_cocycleComparison
    (x : InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) :
    (equivOfIsLeftCointegral φ hφ q hl hl1).symm (cocycleComparison _ φ hφ q x) = x := by
  rw [← equivOfIsLeftCointegral_apply φ hφ q hl hl1, AlgEquiv.symm_apply_apply]

/-- The comparison undoes the inverse of the isomorphism for a left cointegral. -/
@[simp]
theorem cocycleComparison_equivOfIsLeftCointegral_symm
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) :
    cocycleComparison _ φ hφ q ((equivOfIsLeftCointegral φ hφ q hl hl1).symm F) = F := by
  rw [← equivOfIsLeftCointegral_apply φ hφ q hl hl1, AlgEquiv.apply_symm_apply]

end Bijective

section Field

variable {k : Type u} [Field k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] [Group.FG Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q)

/-- For a linearly reductive group over a field and a finitely generated group `Γ`, the comparison
from the invariant word algebra of `Γ` to the algebra of the invariant functions on the crossed
cocycles of `Γ` is bijective. -/
theorem cocycleComparison_bijective_of_isLinearlyReductive
    (hH : Coalgebra.IsLinearlyReductive.{u, a, u} k H) :
    Function.Bijective
      (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) := by
  obtain ⟨l, hl, hl1⟩ :=
    Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp hH
  exact cocycleComparison_bijective_of_isLeftCointegral φ hφ q hl hl1

end Field

end

end

end TauCeti.InvariantWordAlgebra
