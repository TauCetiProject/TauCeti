/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Inflation
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
import TauCeti.Algebra.Category.CommAlgCat.HasColimits
import TauCeti.Algebra.Coalgebra.Comodule.Cointegral
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cointegral
import TauCeti.Algebra.HopfAlgebra.Cointegral.TensorProduct
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The invariant word algebra of a linearly reductive group

Let `G` be an affine group with coordinate ring `H` over a commutative ring `k`, let an abstract
group `Q` act on `G`, and let `q : Γ →* Q` be a homomorphism from a finitely generated group. The
comparison `TauCeti.InvariantWordAlgebra.cocycleComparison` goes from the invariant word algebra of
`Γ` to the algebra of the natural functions on the crossed cocycles of `Γ` with values in `G` that
are invariant under gauge transformations. Let `K` be a flat `k`-algebra such that `K ⊗ H` has a
left cointegral with value `1` at the unit. If `K` is a field, this is the condition that the base
change of `G` to `K` is linearly reductive. This file proves that the comparison becomes an
isomorphism after extension of scalars to `K`. For `K = k` the comparison itself is an
isomorphism.

Choose a surjection `μ : F_n → Γ`. The crossed cocycles of `F_n` are represented by a ring `D`, and
those of `Γ` by the quotient of `D` by the ideal of the relations: the coordinates of the universal
cocycle at each element of the kernel of `μ` are the coordinates of the unit. The invariant
functions on the crossed cocycles of `F_n` are the coinvariants of `D` for the gauge coaction, and
since `K` is flat, extension of scalars to `K` commutes with coinvariants. The proof averages an
element `d` of `K ⊗ D` with the cointegral: the average is the component of the coaction of `d` that
the cointegral selects, and it is a coinvariant.

* An invariant function on the crossed cocycles of `Γ` lifts to an element of `D`. The average of
  the lift is invariant and is also a lift, over `K`. So the comparison is surjective over `K`.
* For each element `d` of the ideal of the relations, the class of the average of `d` in the word
  algebra over `K` is zero, because the two sides of a relation are pullbacks of one element along
  two homomorphisms `F_{n + 1} → F_n` that agree after `μ`. So the class of the average is defined
  on the ring that represents the crossed cocycles of `Γ`, and this gives the inverse over `K`.

## Main results

* `TauCeti.InvariantWordAlgebra.baseChange_cocycleComparison_bijective_of_isLeftCointegral`: the
  comparison is bijective over `K` if `K ⊗ H` has a left cointegral with value `1` at the unit.
* `TauCeti.InvariantWordAlgebra.baseChange_cocycleComparison_bijective_of_isScalarTower`: under the
  same condition, the comparison is bijective over each commutative `K`-algebra.
* `TauCeti.InvariantWordAlgebra.baseChange_cocycleComparison_bijective_of_isLinearlyReductive`: the
  comparison is bijective over a flat field `K` if the base change of the group to `K` is linearly
  reductive.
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
  relatorIdeal relatorIdeal_pointsFunctor)

universe u v w x y a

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

/-- The universal crossed cocycle. -/
private def universal : CrossedCocycle ((φ D).comp η) :=
  E.homEquiv (𝟙 D)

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

/-- The value of an invariant function at the universal crossed cocycle. -/
private def evalUniversal :
    cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η →ₐ[k] D :=
  letI := (gauge φ hφ E).toComoduleAlgebra
  (ComoduleAlgebra.coinvariants k H D).val.comp
    (cocycleInvariantsEquiv (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _)
      (fun _ ↦ Function.surjective_id) η E).toAlgHom

private theorem evalUniversal_apply
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η) :
    letI := (gauge φ hφ E).toComoduleAlgebra
    evalUniversal φ hφ E F =
      (cocycleInvariantsEquiv (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _)
        (fun _ ↦ Function.surjective_id) η E F : D) :=
  rfl

private theorem toLinearMap_evalUniversal :
    letI := (gauge φ hφ E).toComoduleAlgebra
    (evalUniversal φ hφ E).toLinearMap = (ComoduleAlgebra.coinvariants k H D).val.toLinearMap ∘ₗ
      (cocycleInvariantsEquiv (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _)
        (fun _ ↦ Function.surjective_id) η E).toLinearMap :=
  rfl

private theorem evalUniversal_injective : Function.Injective (evalUniversal φ hφ E) := by
  intro F G h
  rw [evalUniversal_apply, evalUniversal_apply] at h
  exact AlgEquiv.injective _ (Subtype.val_injective h)

variable {K : Type x} [CommRing K] [Algebra k K] [Module.Flat k K]

private theorem evalUniversal_baseChange_injective :
    Function.Injective ((evalUniversal φ hφ E).toLinearMap.baseChange K) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (evalUniversal_injective φ hφ E)

variable {l : Module.Dual K (K ⊗[k] H)} (hl : IsLeftCointegral l)

/-- The average of an element of `K ⊗ D` for a left cointegral `l` of `K ⊗ H`, where `D` is the
representing ring: the component of the extended gauge coaction that `l` selects. It is a
coinvariant of `K ⊗ D`, and since `K` is flat, it is a `K`-linear combination of invariant functions
on the crossed cocycles. -/
private def average :
    K ⊗[k] D →ₗ[K]
      K ⊗[k] cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η :=
  letI := (gauge φ hφ E).toComoduleAlgebra
  letI := ComoduleAlgebra.scalarExtension (R := k) (H := H) (A := D) K
  (cocycleInvariantsEquiv (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _)
      (fun _ ↦ Function.surjective_id) η E).symm.toLinearMap.baseChange K ∘ₗ
    (ComoduleAlgebra.coinvariantsScalarExtensionEquiv k H D K).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (ComoduleAlgebra.coinvariants K (K ⊗[k] H) (K ⊗[k] D)).toSubmodule
        (Comodule.coactComponent l) fun d ↦
          ComoduleAlgebra.mem_coinvariants_iff_mem_fixedSubcomodule.mpr
            (hl.coactComponent_mem_fixedSubcomodule d)

private theorem evalUniversal_baseChange_average (d : K ⊗[k] D) :
    letI := (gauge φ hφ E).toComoduleAlgebra
    letI := ComoduleAlgebra.scalarExtension (R := k) (H := H) (A := D) K
    (evalUniversal φ hφ E).toLinearMap.baseChange K (average φ hφ E hl d) =
      Comodule.coactComponent (C := K ⊗[k] H) l d := by
  let := (gauge φ hφ E).toComoduleAlgebra
  let := ComoduleAlgebra.scalarExtension (R := k) (H := H) (A := D) K
  let e := cocycleInvariantsEquiv (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _)
    (fun _ ↦ Function.surjective_id) η E
  have he : (evalUniversal φ hφ E).toLinearMap ∘ₗ e.symm.toLinearMap =
      (ComoduleAlgebra.coinvariants k H D).val.toLinearMap :=
    LinearMap.ext fun a ↦ (evalUniversal_apply φ hφ E _).trans
      (congrArg Subtype.val (e.apply_symm_apply a))
  rw [average, LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he,
    ← AlgHom.coe_tensorProduct_map_id (S := K)]
  refine (ComoduleAlgebra.coe_coinvariantsScalarExtensionEquiv K _).symm.trans ?_
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]
  exact LinearMap.codRestrict_apply _ _ _

private theorem average_evalUniversal_baseChange (hl1 : l 1 = 1)
    (z : K ⊗[k] cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η) :
    average φ hφ E hl ((evalUniversal φ hφ E).toLinearMap.baseChange K z) = z := by
  let := (gauge φ hφ E).toComoduleAlgebra
  let := ComoduleAlgebra.scalarExtension (R := k) (H := H) (A := D) K
  apply evalUniversal_baseChange_injective φ hφ E
  rw [evalUniversal_baseChange_average]
  refine (hl.isProj_coactComponent hl1 (K ⊗[k] D)).map_id _
    (ComoduleAlgebra.mem_coinvariants_iff_mem_fixedSubcomodule.mp ?_)
  let e := cocycleInvariantsEquiv (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (𝟙 _)
    (fun _ ↦ Function.surjective_id) η E
  have h : (evalUniversal φ hφ E).toLinearMap.baseChange K z =
      ComoduleAlgebra.coinvariantsScalarExtensionEquiv k H D K (e.toLinearMap.baseChange K z) := by
    rw [ComoduleAlgebra.coe_coinvariantsScalarExtensionEquiv,
      AlgHom.coe_tensorProduct_map_id (S := K), toLinearMap_evalUniversal,
      LinearMap.baseChange_comp, LinearMap.comp_apply]
  rw [h]
  exact Subtype.property _

end Coordinates

section Restriction

variable {Δ Δ' : Type*} [Group Δ] [Group Δ'] {η : Δ →* Q} {η' : Δ' →* Q} {D D' : CommAlgCat.{a} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η) fun ⦃_ _⦄ b δ g ↦ hφ b (η δ) g).CorepresentableBy D)
  (E' : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp η') fun ⦃_ _⦄ b δ g ↦ hφ b (η' δ) g).CorepresentableBy D')
  (f : Δ →* Δ') (hf : η'.comp f = η)

variable {K : Type x} [CommRing K] [Algebra k K] [Module.Flat k K]
  {l : Module.Dual K (K ⊗[k] H)} (hl : IsLeftCointegral l)

/-- The evaluation at the universal crossed cocycle commutes with the restriction of crossed
cocycles. -/
private theorem evalUniversal_cocycleInvariantsMap
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ η) :
    evalUniversal φ hφ E' (cocycleInvariantsMap _ φ hφ f hf F) =
      (comapHom E E' f fun _ ↦ by rw [MonoidHom.comp_assoc, hf]).hom (evalUniversal φ hφ E F) := by
  rw [evalUniversal_apply, evalUniversal_apply]
  exact cocycleInvariantsEquiv_map _ φ hφ (𝟙 _) (fun _ ↦ Function.surjective_id) E E' f hf F

/-- The average commutes with the pullback along the restriction of crossed cocycles. -/
private theorem baseChange_cocycleInvariantsMap_average (d : K ⊗[k] D) :
    (cocycleInvariantsMap (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ f
        hf).toLinearMap.baseChange K (average φ hφ E hl d) =
      average φ hφ E' hl
        ((comapHom E E' f fun _ ↦ by
          rw [MonoidHom.comp_assoc, hf]).hom.toLinearMap.baseChange K d) := by
  have hα (R : CommAlgCat.{a} k) : ((φ R).comp η').comp f = (φ R).comp η := by
    rw [MonoidHom.comp_assoc, hf]
  let := (gauge φ hφ E).toComoduleAlgebra
  let := (gauge φ hφ E').toComoduleAlgebra
  let := ComoduleAlgebra.scalarExtension (R := k) (H := H) (A := D) K
  let := ComoduleAlgebra.scalarExtension (R := k) (H := H) (A := D') K
  let r : D →ₐ[k] D' := (comapHom E E' f hα).hom
  have hr (a : D) : Comodule.coact (R := k) (C := H) (r a) =
      Algebra.TensorProduct.map r (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a) := by
    rw [ComoduleAlgebra.NaturalAction.coact_toComoduleAlgebra,
      ComoduleAlgebra.NaturalAction.coact_toComoduleAlgebra]
    exact AlgHom.congr_fun (gaugeAction_coactAlgHom_comp _ φ hφ E E'
      (homEquiv_comapHom_apply E E' f hα) (𝟙 _) (DFunLike.congr_fun hf)) a
  have hcomp : (evalUniversal φ hφ E').toLinearMap ∘ₗ
      (cocycleInvariantsMap _ φ hφ f hf).toLinearMap =
        r.toLinearMap ∘ₗ (evalUniversal φ hφ E).toLinearMap :=
    LinearMap.ext (evalUniversal_cocycleInvariantsMap φ hφ E E' f hf)
  apply evalUniversal_baseChange_injective φ hφ E'
  rw [evalUniversal_baseChange_average, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply, evalUniversal_baseChange_average]
  have h := (ComoduleAlgebra.toComoduleHom (Algebra.TensorProduct.map (AlgHom.id K K) r)
    (ComoduleAlgebra.coact_scalarExtension_map K r hr)).map_coactComponent l d
  rwa [ComoduleAlgebra.toComoduleHom_apply, ComoduleAlgebra.toComoduleHom_apply,
    AlgHom.coe_tensorProduct_map_id (S := K)] at h

end Restriction

section Surjection

-- The ring `D` corepresents crossed cocycles for the actions `(φ R).comp (q.comp μ)`. The
-- declaration `corepresentableByRelatorQuotient` expects the actions `((φ R).comp q).comp μ`. The
-- two families agree by `MonoidHom.comp_assoc`, which holds by `rfl`. The declaration
-- `quotientCorepresentableBy` applies to `E` through this equality.
variable {μ : FreeGroup (Fin n) →* Γ} {D : CommAlgCat.{a} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun R ↦ (φ R).comp (q.comp μ)) fun ⦃_ _⦄ b δ g ↦ hφ b (q (μ δ)) g).CorepresentableBy D)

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

variable {K : Type x} [CommRing K] [Algebra k K] [Module.Flat k K]
  {l : Module.Dual K (K ⊗[k] H)} (hl : IsLeftCointegral l)

/-- The class in `K ⊗ A` of the average of an element of `D`, where `A` is the invariant word
algebra. -/
private def averageClass :
    D →ₗ[k] K ⊗[k] InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q :=
  ((ιCocycle _ φ hφ q μ).toLinearMap.baseChange K ∘ₗ average φ hφ E hl).restrictScalars k ∘ₗ
    TensorProduct.mk k K D 1

private theorem averageClass_apply (d : D) :
    averageClass φ hφ q E hl d =
      (ιCocycle _ φ hφ q μ).toLinearMap.baseChange K (average φ hφ E hl (1 ⊗ₜ d)) :=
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
        (ιCocycle _ φ hφ q ν).toLinearMap.baseChange K (average φ hφ E' hl (1 ⊗ₜ x)) := by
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
    have hι : (ιCocycle _ φ hφ q μ).toLinearMap ∘ₗ
        (cocycleInvariantsMap _ φ hφ (w γ) hr).toLinearMap = (ιCocycle _ φ hφ q ν).toLinearMap :=
      LinearMap.ext (ιCocycle_cocycleInvariantsMap _ φ hφ q _ hw)
    rw [averageClass_apply, ← hι, LinearMap.baseChange_comp, LinearMap.comp_apply,
      baseChange_cocycleInvariantsMap_average φ hφ E' E (w γ) hr hl, LinearMap.baseChange_tmul,
      AlgHom.toLinearMap_apply, hx]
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
private theorem baseChange_bijective_of_surjective (hμ : Function.Surjective μ) (hl1 : l 1 = 1) :
    Function.Bijective ((cocycleComparison _ φ hφ q).toLinearMap.baseChange K) := by
  let I := relations φ hφ q E
  let Eq' := quotientCorepresentableBy φ hφ q E hμ
  let i := cocycleInvariantsMap (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ (η' := q) μ rfl
  have hp : comapHom E Eq' μ (fun _ ↦ rfl) = CommAlgCat.quotientMk I :=
    comapHom_quotientCorepresentableBy φ hφ q E hμ
  have hev (F) : evalUniversal φ hφ Eq' (i F) = Ideal.Quotient.mk I (evalUniversal φ hφ E F) := by
    rw [evalUniversal_cocycleInvariantsMap φ hφ E Eq' μ rfl, hp, CommAlgCat.quotientMk_apply]
  -- The class of the average vanishes on the relations. This gives the inverse.
  have hker : I.restrictScalars k ≤ LinearMap.ker (averageClass φ hφ q E hl) := fun d hd ↦
    LinearMap.mem_ker.mpr <|
      averageClass_eq_zero φ hφ q E hl ((Submodule.restrictScalars_mem k I d).mp hd)
  let c : (D ⧸ I) →ₗ[k] _ := (I.restrictScalars k).liftQ (averageClass φ hφ q E hl) hker ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  have hc (d : D) : c (Ideal.Quotient.mk I d) = averageClass φ hφ q E hl d := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← Ideal.Quotient.mk_eq_mk,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  let s := (c ∘ₗ (evalUniversal φ hφ Eq').toLinearMap).liftBaseChange K
  have hleft : s ∘ₗ (cocycleComparison _ φ hφ q).toLinearMap.baseChange K = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun a x ↦ ?_
    obtain ⟨F, rfl⟩ := ιCocycle_surjective _ φ hφ q hμ x
    have h := average_evalUniversal_baseChange φ hφ E hl hl1 (1 ⊗ₜ F)
    rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply] at h
    simp [s, cocycleComparison_ιCocycle, i, hev, hc, averageClass_apply, h,
      TensorProduct.smul_tmul']
  have hright : (cocycleComparison _ φ hφ q).toLinearMap.baseChange K ∘ₗ s = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun a F ↦ ?_
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (evalUniversal φ hφ Eq' F)
    have h := average_evalUniversal_baseChange φ hφ Eq' hl hl1 (1 ⊗ₜ F)
    rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply] at h
    have h' : (cocycleComparison _ φ hφ q).toLinearMap ∘ₗ (ιCocycle _ φ hφ q μ).toLinearMap =
        i.toLinearMap := LinearMap.ext (cocycleComparison_ιCocycle _ φ hφ q μ)
    have key : (cocycleComparison _ φ hφ q).toLinearMap.baseChange K
        (averageClass φ hφ q E hl d) = 1 ⊗ₜ F := by
      rw [averageClass_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h',
        baseChange_cocycleInvariantsMap_average φ hφ E Eq' μ rfl hl, hp, LinearMap.baseChange_tmul,
        AlgHom.toLinearMap_apply, CommAlgCat.quotientMk_apply, hd, h]
    have hs : s (a ⊗ₜ F) = a • averageClass φ hφ q E hl d := by
      rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← hd, hc]
    simp [hs, key, TensorProduct.smul_tmul']
  exact Function.bijective_iff_has_inverse.mpr
    ⟨s, LinearMap.congr_fun hleft, LinearMap.congr_fun hright⟩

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

/-- **The comparison after a flat extension of scalars.** Let `H` be the coordinate ring of an
affine group over `k`, and let `K` be a flat `k`-algebra such that `K ⊗ H` has a left cointegral
with value `1` at the unit. For a finitely generated group `Γ`, the comparison from the invariant
word algebra of `Γ` to the algebra of the invariant functions on the crossed cocycles of `Γ` becomes
bijective after extension of scalars to `K`. -/
theorem baseChange_cocycleComparison_bijective_of_isLeftCointegral {K : Type x} [CommRing K]
    [Algebra k K] [Module.Flat k K] {l : Module.Dual K (K ⊗[k] H)} (hl : IsLeftCointegral l)
    (hl1 : l 1 = 1) :
    Function.Bijective (Algebra.TensorProduct.map (.id K K)
      (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q)) := by
  obtain ⟨I, _, μ, hμ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG Γ›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hμ' : Function.Surjective (μ.comp (FreeGroup.freeGroupCongr e).symm.toMonoidHom) :=
    hμ.comp (FreeGroup.freeGroupCongr e).symm.surjective
  have : Small.{a} k := small_of_injective (Bialgebra.algebraMap_injective (R := k) H)
  have E := crossedCocycleFunctor.corepresentableBySigma
    (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun R ↦ (φ R).comp (q.comp (μ.comp
      (FreeGroup.freeGroupCongr e).symm.toMonoidHom))) (fun ⦃_ _⦄ b δ g ↦ hφ b _ g)
    (HopfAlgebra.pointsCorepresentableBy H)
  rw [AlgHom.coe_tensorProduct_map_id (S := K)]
  exact baseChange_bijective_of_surjective φ hφ q E hl hμ' hl1

/-- Let `K` be a flat `k`-algebra such that `K ⊗ H` has a left cointegral with value `1` at the
unit. Then the comparison becomes bijective after extension of scalars to each commutative
`K`-algebra `L`, which need not be flat. -/
theorem baseChange_cocycleComparison_bijective_of_isScalarTower {K : Type x} [CommRing K]
    [Algebra k K] [Module.Flat k K] {l : Module.Dual K (K ⊗[k] H)} (hl : IsLeftCointegral l)
    (hl1 : l 1 = 1) (L : Type y) [CommRing L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
    Function.Bijective (Algebra.TensorProduct.map (.id L L)
      (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q)) := by
  have h := baseChange_cocycleComparison_bijective_of_isLeftCointegral φ hφ q hl hl1
  rw [AlgHom.coe_tensorProduct_map_id (S := K)] at h
  rw [AlgHom.coe_tensorProduct_map_id (S := L)]
  exact LinearMap.baseChange_bijective_of_isScalarTower L h

/-- **The invariant word algebra as an algebra of invariants.** Let the coordinate ring `H` of an
affine group have a left cointegral with value `1` at the unit, and let `Γ` be a finitely generated
group. Then the comparison from the invariant word algebra of `Γ` to the algebra of the invariant
functions on the crossed cocycles of `Γ` is bijective. -/
theorem cocycleComparison_bijective_of_isLeftCointegral {l : Module.Dual k H}
    (hl : IsLeftCointegral l) (hl1 : l 1 = 1) :
    Function.Bijective
      (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) := by
  have h := baseChange_cocycleComparison_bijective_of_isLeftCointegral φ hφ q (hl.baseChange k)
    (by rw [Module.Dual.baseChange_apply_one, hl1, map_one])
  rwa [AlgHom.coe_tensorProduct_map_id (S := k), LinearMap.baseChange_bijective_iff,
    AlgHom.coe_toLinearMap] at h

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

section FlatField

variable {k : Type u} [CommRing k] {K : Type x} [Field K] [Algebra k K] [Module.Flat k K]
  {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] [Group.FG Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q)

/-- Let `G` be an affine group over a commutative ring `k`, and let `K` be a field that is flat over
`k`, such that the base change of `G` to `K` is linearly reductive. For a finitely generated group
`Γ`, the comparison from the invariant word algebra of `Γ` to the algebra of the invariant functions
on the crossed cocycles of `Γ` becomes bijective after extension of scalars to `K`. -/
theorem baseChange_cocycleComparison_bijective_of_isLinearlyReductive
    (hH : Coalgebra.IsLinearlyReductive.{x, max x a, x} K (K ⊗[k] H)) :
    Function.Bijective (Algebra.TensorProduct.map (.id K K)
      (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q)) := by
  obtain ⟨l, hl, hl1⟩ :=
    Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp hH
  exact baseChange_cocycleComparison_bijective_of_isLeftCointegral φ hφ q hl hl1

end FlatField

end

end

end TauCeti.InvariantWordAlgebra
