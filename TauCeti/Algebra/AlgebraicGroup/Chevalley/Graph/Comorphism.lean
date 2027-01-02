/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Graph.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedMapValue
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso

/-!
# Graph automorphisms on the coordinate algebra of a Chevalley group

Let `𝒢` be the simply connected Chevalley group scheme of Dynkin type `t`, with coordinate Hopf
algebra `ℤ[𝒢]`, and let `σ` be a symmetry of the Dynkin diagram. The graph automorphisms `γ_σ` of
the groups `𝒢(A)` are natural in the commutative ring `A`, so by the Yoneda lemma they come from an
automorphism of the Hopf algebra `ℤ[𝒢]`. This file constructs it, and its base change to a
commutative ring `K`.

The automorphism `γ` of `ℤ[𝒢]` attached to `σ` here is normalized so that `γ_σ` is `x ↦ x ∘ γ⁻¹` on
points. So `σ ↦ γ` is multiplicative, and for an endomorphism `φ` of a `K`-algebra `B` the map
`γ_σ ∘ 𝒢(φ)` is the twisted endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of `BialgEquiv.twistedMapValue`.

## Main definitions

* `TauCeti.DynkinType.chevalleyGraphIso`: the automorphism of `ℤ[𝒢]` attached to `σ`.
* `TauCeti.DynkinType.chevalleyGraphBialgEquiv`: the automorphism of `K ⊗ ℤ[𝒢]` attached to `σ`.

## Main results

* `TauCeti.DynkinType.mulEquiv_mapDomain_chevalleyGraphIso_inv`: its effect on points.
* `TauCeti.DynkinType.eq_chevalleyGraphIso`: this effect characterizes `chevalleyGraphIso`.
* `TauCeti.DynkinType.chevalleyGraphIso_mul`, `TauCeti.DynkinType.chevalleyGraphBialgEquiv_mul`:
  multiplicativity in `σ`.
* `TauCeti.DynkinType.twistedMapValue_chevalleyGraphBialgEquiv`: the map `γ_σ ∘ 𝒢(φ)` as a twisted
  endomorphism.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016), Chapter 10.
* B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes I*, Panoramas et Synthèses
  42–43 (2014), §7.1.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

namespace TauCeti.DynkinType

universe v w

variable {t : DynkinType} (ht : t.Valid) {σ τ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- The identifications of the points of `ℤ[𝒢]` with matrices, twisted by `γ_σ` on one side, are
natural in the value ring. -/
private theorem mulEquiv_mapValue_eq_chevalleyGraphAut {A : CommAlgCat.{v} ℤ} {B : CommAlgCat.{w} ℤ}
    (φ : A →ₐ[ℤ] B)
    (x y : HopfAlgebra.points (R := ℤ) (H := (t.scChevalleyDatum ht).coordinateHopfAlgebra) A)
    (h : ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv x =
      t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv y)) :
    ((t.scChevalleyDatum ht).pointsPresentation B).mulEquiv (AlgHom.mapValue φ x) =
      t.chevalleyGraphAut ht hσ B
        (((t.scChevalleyDatum ht).pointsPresentation B).mulEquiv (AlgHom.mapValue φ y)) := by
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply,
    GeneralLinear.IntegralPointsPresentation.mulEquiv_toConv_comp
      (ChevalleyDatum.pointsPresentation _ A),
    GeneralLinear.IntegralPointsPresentation.mulEquiv_toConv_comp
      (ChevalleyDatum.pointsPresentation _ A),
    toConv_ofConv, toConv_ofConv, h, map_chevalleyGraphAut]

/-- **The graph automorphism on the coordinate Hopf algebra** `ℤ[𝒢]` of the simply connected
Chevalley group: the automorphism `γ` such that the graph automorphism `γ_σ` of `𝒢(A)` is
`x ↦ x ∘ γ⁻¹`, for every commutative ring `A`
(`TauCeti.DynkinType.mulEquiv_mapDomain_chevalleyGraphIso_inv`). -/
noncomputable def chevalleyGraphIso :
    (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅ (t.scChevalleyDatum ht).coordinateHopfAlgebra :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ (t.scChevalleyDatum ht).points A)
    (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv)
    (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv.trans
      (t.chevalleyGraphAut ht hσ A))
    (fun φ x y h ↦ t.mulEquiv_mapValue_eq_chevalleyGraphAut ht hσ φ.hom x y h)

/-- Precomposition with the inverse of `chevalleyGraphIso` is the graph automorphism on points, with
values in a commutative ring in any universe. -/
-- With plain `simp` this never applies, because `mapDomain_apply` rewrites the left side first.
@[simp↓]
theorem mulEquiv_mapDomain_chevalleyGraphIso_inv {A : CommAlgCat.{v} ℤ}
    (q : HopfAlgebra.points (R := ℤ) (H := (t.scChevalleyDatum ht).coordinateHopfAlgebra) A) :
    ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv
        (BialgHom.mapDomain (t.chevalleyGraphIso ht hσ).inv.hom q) =
      t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv q) := by
  rw [BialgHom.mapDomain_apply, chevalleyGraphIso, ← MulEquiv.trans_apply]
  exact CommHopfAlgCat.apply_comp_isoOfPoints_inv (fun A ↦ (t.scChevalleyDatum ht).points A)
    (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv)
    (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv.trans
      (t.chevalleyGraphAut ht hσ A))
    (fun φ x y h ↦ t.mulEquiv_mapValue_eq_chevalleyGraphAut ht hσ φ.hom x y h)
    ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv
    (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv.trans (t.chevalleyGraphAut ht hσ A))
    (fun _ φ x y h ↦ t.mulEquiv_mapValue_eq_chevalleyGraphAut ht hσ φ x y h) q

/-- `chevalleyGraphIso` is the only automorphism of `ℤ[𝒢]` whose inverse induces `γ_σ` on points. It
is enough to consider points with values in rings of the lowest universe. -/
theorem eq_chevalleyGraphIso
    {i : (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅
      (t.scChevalleyDatum ht).coordinateHopfAlgebra}
    (hi : ∀ (A : CommAlgCat.{0} ℤ)
      (q : HopfAlgebra.points (R := ℤ) (H := (t.scChevalleyDatum ht).coordinateHopfAlgebra) A),
      ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv (BialgHom.mapDomain i.inv.hom q) =
        t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv q)) :
    i = t.chevalleyGraphIso ht hσ :=
  Iso.ext_inv <| CommHopfAlgCat.hom_ext_of_apply_points
    (fun A ↦ ((t.scChevalleyDatum ht).pointsPresentation A).mulEquiv)
    (fun _ ↦ MulEquiv.injective _) fun A q ↦ by
      rw [← BialgHom.mapDomain_apply, ← BialgHom.mapDomain_apply, hi,
        mulEquiv_mapDomain_chevalleyGraphIso_inv]

/-- The identity symmetry of the diagram gives the identity of `ℤ[𝒢]`. -/
@[simp]
theorem chevalleyGraphIso_one :
    t.chevalleyGraphIso ht t.diagramSymmetry.one_mem = Iso.refl _ :=
  (t.eq_chevalleyGraphIso ht _ fun A q ↦ by
    rw [chevalleyGraphAut_one, MulAut.one_apply, BialgHom.mapDomain_apply]
    exact congrArg _ (CommHopfAlgCat.toConv_comp_id_hom q)).symm

/-- The automorphism of `ℤ[𝒢]` attached to `σ τ` is that attached to `τ` followed by that attached
to `σ`. -/
@[simp]
theorem chevalleyGraphIso_mul (hτ : τ ∈ t.diagramSymmetry) :
    t.chevalleyGraphIso ht (t.diagramSymmetry.mul_mem hσ hτ) =
      t.chevalleyGraphIso ht hτ ≪≫ t.chevalleyGraphIso ht hσ :=
  (t.eq_chevalleyGraphIso ht _ fun A q ↦ by
    rw [chevalleyGraphAut_mul ht hσ hτ, MulAut.mul_apply,
      ← mulEquiv_mapDomain_chevalleyGraphIso_inv, ← mulEquiv_mapDomain_chevalleyGraphIso_inv,
      BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
    exact congrArg _ (CommHopfAlgCat.toConv_comp_comp_hom _ _ q)).symm

/-- The inverse symmetry of the diagram gives the inverse automorphism of `ℤ[𝒢]`. -/
@[simp]
theorem chevalleyGraphIso_inv_mem_eq_symm :
    t.chevalleyGraphIso ht (t.diagramSymmetry.inv_mem hσ) = (t.chevalleyGraphIso ht hσ).symm :=
  (t.eq_chevalleyGraphIso ht _ fun A q ↦ by
    apply (t.chevalleyGraphAut ht hσ A).injective
    rw [chevalleyGraphAut_inv ht hσ, MulAut.apply_inv_self,
      ← mulEquiv_mapDomain_chevalleyGraphIso_inv, BialgHom.mapDomain_apply,
      BialgHom.mapDomain_apply, ofConv_toConv]
    exact congrArg _
      (CommHopfAlgCat.toConv_comp_inv_comp_hom (t.chevalleyGraphIso ht hσ).symm q)).symm

section BaseChange

variable (K : Type*) [CommRing K]

/-- **The graph automorphism over a commutative ring** `K`: the automorphism of the bialgebra
`K ⊗ ℤ[𝒢]` obtained from `chevalleyGraphIso` by base change. -/
noncomputable def chevalleyGraphBialgEquiv :
    K ⊗[ℤ] (t.scChevalleyDatum ht).coordinateHopfAlgebra ≃ₐc[K]
      K ⊗[ℤ] (t.scChevalleyDatum ht).coordinateHopfAlgebra :=
  CommHopfAlgCat.ofIso
    ((CommHopfAlgCat.baseChangeFunctor (K := K)).mapIso (t.chevalleyGraphIso ht hσ))

@[simp↓]
theorem chevalleyGraphBialgEquiv_tmul (s : K) (h : (t.scChevalleyDatum ht).coordinateHopfAlgebra) :
    t.chevalleyGraphBialgEquiv ht hσ K (s ⊗ₜ h) = s ⊗ₜ (t.chevalleyGraphIso ht hσ).hom.hom h := by
  rw [chevalleyGraphBialgEquiv, _root_.CommHopfAlgCat.ofIso_apply, Functor.mapIso_hom]
  exact CommHopfAlgCat.baseChangeMap_apply_tmul _ s h

@[simp↓]
theorem chevalleyGraphBialgEquiv_symm_tmul (s : K)
    (h : (t.scChevalleyDatum ht).coordinateHopfAlgebra) :
    (t.chevalleyGraphBialgEquiv ht hσ K).symm (s ⊗ₜ h) =
      s ⊗ₜ (t.chevalleyGraphIso ht hσ).inv.hom h := by
  refine (_root_.CommHopfAlgCat.ofIso_symm_apply _ _).trans ?_
  rw [Functor.mapIso_inv]
  exact CommHopfAlgCat.baseChangeMap_apply_tmul _ s h

/-- The identity symmetry of the diagram gives the identity of `K ⊗ ℤ[𝒢]`. -/
@[simp]
theorem chevalleyGraphBialgEquiv_one :
    t.chevalleyGraphBialgEquiv ht t.diagramSymmetry.one_mem K = .refl K _ :=
  BialgEquiv.ext fun x ↦ by
    rw [chevalleyGraphBialgEquiv, chevalleyGraphIso_one, Functor.mapIso_refl,
      _root_.CommHopfAlgCat.ofIso_apply, Iso.refl_hom, ConcreteCategory.id_apply,
      BialgEquiv.refl_apply]

/-- The automorphism of `K ⊗ ℤ[𝒢]` attached to `σ τ` is that attached to `τ` followed by that
attached to `σ`. -/
@[simp]
theorem chevalleyGraphBialgEquiv_mul (hτ : τ ∈ t.diagramSymmetry) :
    t.chevalleyGraphBialgEquiv ht (t.diagramSymmetry.mul_mem hσ hτ) K =
      (t.chevalleyGraphBialgEquiv ht hτ K).trans (t.chevalleyGraphBialgEquiv ht hσ K) :=
  BialgEquiv.ext fun x ↦ by
    rw [BialgEquiv.trans_apply, chevalleyGraphBialgEquiv, chevalleyGraphIso_mul ht hσ hτ,
      Functor.mapIso_trans, _root_.CommHopfAlgCat.ofIso_apply, Iso.trans_hom,
      ConcreteCategory.comp_apply, chevalleyGraphBialgEquiv, chevalleyGraphBialgEquiv,
      _root_.CommHopfAlgCat.ofIso_apply, _root_.CommHopfAlgCat.ofIso_apply]

/-- The inverse symmetry of the diagram gives the inverse automorphism of `K ⊗ ℤ[𝒢]`. -/
@[simp]
theorem chevalleyGraphBialgEquiv_inv :
    t.chevalleyGraphBialgEquiv ht (t.diagramSymmetry.inv_mem hσ) K =
      (t.chevalleyGraphBialgEquiv ht hσ K).symm :=
  BialgEquiv.ext fun x ↦ by
    rw [chevalleyGraphBialgEquiv, chevalleyGraphIso_inv_mem_eq_symm ht hσ, Functor.mapIso_symm,
      chevalleyGraphBialgEquiv, _root_.CommHopfAlgCat.ofIso_apply, Iso.symm_hom]
    exact (_root_.CommHopfAlgCat.ofIso_symm_apply
      (CommHopfAlgCat.baseChangeFunctor.mapIso (t.chevalleyGraphIso ht hσ)) x).symm

variable {K} {B : Type*} [CommRing B] [Algebra K B]

/-- The graph automorphism `γ_σ` of the matrix points over a `K`-algebra is precomposition with the
inverse of `chevalleyGraphBialgEquiv` on the points of the base change to `K`. -/
theorem baseChangePointsMulEquiv_chevalleyGraphAut (g : (t.scChevalleyDatum ht).points B) :
    (t.scChevalleyDatum ht).baseChangePointsMulEquiv K B (t.chevalleyGraphAut ht hσ B g) =
      BialgHom.mapDomain (t.chevalleyGraphBialgEquiv ht hσ K).symm.toBialgHom
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv K B g) := by
  obtain ⟨q, rfl⟩ := ((t.scChevalleyDatum ht).pointsPresentation B).mulEquiv
    (A := CommAlgCat.of ℤ B) |>.surjective g
  refine WithConv.ofConv_injective (Algebra.TensorProduct.ext' fun s h ↦ ?_)
  have hq := t.mulEquiv_mapDomain_chevalleyGraphIso_inv ht hσ (A := CommAlgCat.of ℤ B) q
  rw [BialgHom.mapDomain_apply_apply, BialgEquiv.coe_toBialgHom, chevalleyGraphBialgEquiv_symm_tmul,
    ChevalleyDatum.baseChangePointsMulEquiv_apply_tmul,
    ChevalleyDatum.baseChangePointsMulEquiv_apply_tmul, ← hq, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, BialgHom.mapDomain_apply_apply]

/-- **Graph–field maps as twisted endomorphisms.** For an endomorphism `φ` of a `K`-algebra `B`, the
map `γ_σ ∘ 𝒢(φ)` on the matrix points over `B` is the endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of the points
of the base change to `K`, where `γ` is `chevalleyGraphBialgEquiv`. -/
theorem twistedMapValue_chevalleyGraphBialgEquiv (φ : B →ₐ[K] B)
    (g : (t.scChevalleyDatum ht).points B) :
    (t.chevalleyGraphBialgEquiv ht hσ K).twistedMapValue φ
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv K B g) =
      (t.scChevalleyDatum ht).baseChangePointsMulEquiv K B
        ((t.chevalleyGraphAut ht hσ B).toMonoidHom.comp
          (((t.scChevalleyDatum ht).pointsPresentation B).map
            ((t.scChevalleyDatum ht).pointsPresentation B) φ) g) := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, baseChangePointsMulEquiv_chevalleyGraphAut,
    ← ChevalleyDatum.mapValue_baseChangePointsMulEquiv, BialgEquiv.twistedMapValue_def,
    MonoidHom.comp_apply]

end BaseChange

end TauCeti.DynkinType
