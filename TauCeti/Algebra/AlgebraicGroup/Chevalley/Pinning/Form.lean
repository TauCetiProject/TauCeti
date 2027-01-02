/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Form
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Pinning.GraphAutomorphism

/-!
# The points of a quasi-split form of a Chevalley group

Let `𝒢` be the simply connected Chevalley group scheme over `ℤ` of type `t`, with its standard
pinning (`TauCeti.DynkinType.ChevalleyDatum.pinning`), and let `G` be a form of `𝒢` over a ring `R`
which is split by an isomorphism `f` over an `R`-algebra `S`. Let `s` be an automorphism of `S` over
`R`, and suppose that the automorphism `s(f)⁻¹ ∘ f` of `𝒢_S`, which is the value at `s` of the
cocycle of `f`, is the pinned automorphism given by a symmetry `σ` of the Dynkin diagram. For a
Galois extension of fields and for all `s`, this says that `G` is the quasi-split form of `𝒢` given
by an action of the Galois group on the Dynkin diagram.

The pinned automorphism is the graph automorphism `γ_σ` on points
(`TauCeti.DynkinType.mulEquiv_mapDomain_inv_of_isPinnedIso`). Therefore the splitting `f` identifies
the points of `G` with the fixed points of an explicit endomorphism of a group of matrices: if `φ`
is an endomorphism of an `S`-algebra `B` which acts on `S` by `s`, and `A` is the ring of elements
of `B` fixed by `φ`, then `G(A)` is the group of fixed points of `γ_σ ∘ 𝒢(φ)` in `𝒢(B)`.

The rings need not be fields. Let `O` be the ring of integers of a nonarchimedean local field `K`,
of any characteristic, and let `S` be the ring of integers of the completion `L` of the maximal
unramified extension of `K`. For a form `G` over `O` which splits over `S` and for the Frobenius `φ`
of `L`, the results describe `G(K)` as the fixed points of `γ_σ ∘ 𝒢(φ)` in `𝒢(L)`, and its subgroup
`G(O)` as the image of the fixed points in `𝒢(S)`.

## Main results

* `TauCeti.DynkinType.twistedMapValue_ofIso_mapIso`: the endomorphism of the points of `𝒢_R` given
  by a pinned automorphism and an endomorphism `φ` of the values is `γ_σ ∘ 𝒢(φ)`.
* `TauCeti.DynkinType.range_formPointsHom_eq_map_fixedSubgroup`: **the points of a quasi-split form
  are the fixed points of `γ_σ ∘ 𝒢(φ)`**.
* `TauCeti.DynkinType.range_formPointsHom_comp_mapValue_eq_map_fixedSubgroup`: the subgroup of
  integral points in this description.
* `TauCeti.DynkinType.range_formPointsHom_eq_map_fixedSubgroup_of_formCocycle`: the first
  description for a form over a field, in terms of its Galois cocycle, in characteristic zero.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016), Chapters 10
  and 11.
* B. Conrad, *Reductive Group Schemes* (2014), §7.
* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations and L-functions*
  (1979), §3.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.DynkinType

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

variable {t : DynkinType} {ht : t.Valid} {σ : Equiv.Perm (Fin t.rank)}
  {hσ : σ ∈ t.diagramSymmetry}

/-- **Twisted endomorphisms of the points are graph–field endomorphisms.** Let `e` be the
automorphism of the coordinate Hopf algebra which is pinned over the diagram symmetry `σ`. For an
endomorphism `φ` of an `R`-algebra `B`, the endomorphism `x ↦ φ ∘ x ∘ e⁻¹` of the `B`-points of the
Chevalley group over `R` is `γ_σ ∘ 𝒢(φ)` on matrices. -/
theorem twistedMapValue_ofIso_mapIso {R : Type} [CommRing R]
    {e : (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅
      (t.scChevalleyDatum ht).coordinateHopfAlgebra}
    (he : (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e)
    {B : Type*} [CommRing B] [Algebra R B] (φ : B →ₐ[R] B) (g : (t.scChevalleyDatum ht).points B) :
    (_root_.CommHopfAlgCat.ofIso
        ((CommHopfAlgCat.baseChangeFunctor (K := R)).mapIso e)).twistedMapValue φ
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B g) =
      (t.scChevalleyDatum ht).baseChangePointsMulEquiv R B (t.chevalleyGraphAut ht hσ B
        (((t.scChevalleyDatum ht).pointsPresentation B).map
          ((t.scChevalleyDatum ht).pointsPresentation B) φ g)) := by
  rw [← mapDomain_mapIso_inv_of_isPinnedIso he, ← ChevalleyDatum.mapValue_baseChangePointsMulEquiv,
    BialgEquiv.twistedMapValue_def, MonoidHom.comp_apply]
  exact congrArg (BialgHom.mapDomain · _)
    (BialgHom.ext fun x ↦ _root_.CommHopfAlgCat.ofIso_symm_apply _ x)

section Form

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {H : _root_.CommHopfAlgCat.{0} R}
  (f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S)
    (CommHopfAlgCat.baseChange (K := R) (t.scChevalleyDatum ht).coordinateHopfAlgebra))
  {s : S ≃ₐ[R] S}
  {e : (t.scChevalleyDatum ht).coordinateHopfAlgebra ≅
    (t.scChevalleyDatum ht).coordinateHopfAlgebra}

/-- Through the splitting `f`, the automorphism `s` acts on the functions on the Chevalley group
over `R` as the automorphism `e`. -/
private theorem symm_one_tmul_eq_smul
    (hf : _root_.CommHopfAlgCat.ofHom (f.inv.hom.scalarConj s) ≫ f.hom =
      ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso
        ((CommHopfAlgCat.baseChangeFunctor (K := R)).mapIso e)).hom)
    (h : CommHopfAlgCat.baseChange (K := R) (t.scChevalleyDatum ht).coordinateHopfAlgebra) :
    (_root_.CommHopfAlgCat.ofIso f).symm (1 ⊗ₜ _root_.CommHopfAlgCat.ofIso
        ((CommHopfAlgCat.baseChangeFunctor (K := R)).mapIso e) h) =
      s • (_root_.CommHopfAlgCat.ofIso f).symm (1 ⊗ₜ h) := by
  rw [← Iso.eq_comp_inv, Functor.mapIso_hom] at hf
  refine (BialgEquiv.symm_one_tmul_eq_smul_iff _).mpr ?_ h
  have hsymm : (_root_.CommHopfAlgCat.ofIso f).symm.toBialgHom = f.inv.hom :=
    BialgHom.ext fun x ↦ _root_.CommHopfAlgCat.ofIso_symm_apply f x
  rw [hsymm, CommHopfAlgCat.coe_ofIso, ← CommHopfAlgCat.hom_baseChangeMap,
    ← CommHopfAlgCat.baseChangeFunctor_map, ← _root_.CommHopfAlgCat.hom_comp, ← hf,
    _root_.CommHopfAlgCat.hom_ofHom]

/-- **The points of a quasi-split form are the fixed points of a graph–field endomorphism.** Let `f`
be a splitting over `S` of a form `G` over `R` of the simply connected Chevalley group `𝒢`, and
suppose that `s(f)⁻¹ ∘ f` is the base change of the automorphism `e` of `𝒢` which is pinned over the
symmetry `σ` of the Dynkin diagram. Let `φ` be an endomorphism of an `S`-algebra `B` which acts on
`S` by `s`, and let `j : A → B` be injective with image the fixed ring of `φ`. Then `f` identifies
`G(A)` with the group of fixed points of `γ_σ ∘ 𝒢(φ)` in `𝒢(B)`, where `γ_σ` is the graph
automorphism. -/
theorem range_formPointsHom_eq_map_fixedSubgroup
    (he : (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e)
    (hf : _root_.CommHopfAlgCat.ofHom (f.inv.hom.scalarConj s) ≫ f.hom =
      ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso
        ((CommHopfAlgCat.baseChangeFunctor (K := R)).mapIso e)).hom)
    {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] {φ : B →ₐ[R] B} (hφ : ∀ l, φ (algebraMap S B l) = algebraMap S B (s l))
    {j : A →ₐ[R] B} (hj : Function.Injective j) (hfix : {b | φ b = b} = Set.range j) :
    ((_root_.CommHopfAlgCat.ofIso f).formPointsHom j).range =
      (fixedSubgroup ((t.chevalleyGraphAut ht hσ B).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation B).map
          ((t.scChevalleyDatum ht).pointsPresentation B) φ))).map
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B).toMonoidHom := by
  rw [BialgEquiv.range_formPointsHom _ (symm_one_tmul_eq_smul f hf) hφ hj hfix]
  exact (map_fixedSubgroup_eq _
    (MonoidHom.ext fun g ↦ (twistedMapValue_ofIso_mapIso he φ g).symm)).symm

/-- **The integral points of a quasi-split form.** In the situation of
`TauCeti.DynkinType.range_formPointsHom_eq_map_fixedSubgroup`, for rings `A₀` and `B₀` in place of
`A` and `B`, consider homomorphisms `i : A₀ → A` and `q : B₀ → B` to larger rings. Then the
identification over `B` carries the image of `G(A₀)` in `G(A)` to the image in `𝒢(B)` of the fixed
points of `γ_σ ∘ 𝒢(φ)` in `𝒢(B₀)`. This applies to the rings of integers `A₀` and `B₀` of valued
fields `A` and `B`. -/
theorem range_formPointsHom_comp_mapValue_eq_map_fixedSubgroup
    (he : (t.scRootModel ht).IsPinnedIso (t.scRootModel ht) (t.diagramAut ht hσ) e)
    (hf : _root_.CommHopfAlgCat.ofHom (f.inv.hom.scalarConj s) ≫ f.hom =
      ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso
        ((CommHopfAlgCat.baseChangeFunctor (K := R)).mapIso e)).hom)
    {A₀ A B₀ B : Type*} [CommRing A₀] [Algebra R A₀] [CommRing A] [Algebra R A]
    [CommRing B₀] [Algebra S B₀] [Algebra R B₀] [IsScalarTower R S B₀]
    [CommRing B] [Algebra S B] [Algebra R B] [IsScalarTower R S B] {φ : B₀ →ₐ[R] B₀}
    (hφ : ∀ l, φ (algebraMap S B₀ l) = algebraMap S B₀ (s l))
    {j₀ : A₀ →ₐ[R] B₀} (hj₀ : Function.Injective j₀) (hfix : {b | φ b = b} = Set.range j₀)
    {j : A →ₐ[R] B} (i : A₀ →ₐ[R] A) (q : B₀ →ₐ[S] B)
    (hij : j.comp i = (q.restrictScalars R).comp j₀) :
    (((_root_.CommHopfAlgCat.ofIso f).formPointsHom j).comp (AlgHom.mapValue i)).range =
      ((fixedSubgroup ((t.chevalleyGraphAut ht hσ B₀).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation B₀).map
          ((t.scChevalleyDatum ht).pointsPresentation B₀) φ))).map
        (((t.scChevalleyDatum ht).pointsPresentation B₀).map
          ((t.scChevalleyDatum ht).pointsPresentation B) q)).map
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv R B).toMonoidHom := by
  have h : ((_root_.CommHopfAlgCat.ofIso f).formPointsHom j).comp (AlgHom.mapValue i) =
      (AlgHom.mapValue (q.restrictScalars R)).comp
        ((_root_.CommHopfAlgCat.ofIso f).formPointsHom j₀) := by
    refine MonoidHom.ext fun x ↦ ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, BialgEquiv.formPointsHom_apply,
      BialgEquiv.formPointsHom_apply, BialgEquiv.mapValue_formPointsMulEquiv]
    rw [AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, hij]
  rw [h, MonoidHom.range_comp, range_formPointsHom_eq_map_fixedSubgroup f he hf hφ hj₀ hfix,
    Subgroup.map_map, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun g ↦ ?_
  exact (t.scChevalleyDatum ht).mapValue_baseChangePointsMulEquiv (q.restrictScalars R) g

end Form

section Galois

variable {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero L] [Algebra.IsIntegral k L]
  {H : _root_.CommHopfAlgCat.{0} k}
  (f : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L)
    (CommHopfAlgCat.baseChange (K := k) (t.scChevalleyDatum ht).coordinateHopfAlgebra))
  {s : Gal(L/k)}

/-- **The points of a quasi-split group over a field are the fixed points of a graph–field
endomorphism.** Let `G` be a form over a field `k` of the simply connected Chevalley group `𝒢`,
split by `f` over a Galois extension `L` of characteristic zero, and suppose that the value at `s`
of the cocycle of `f` is pinned over the symmetry `σ` of the Dynkin diagram. Let `φ` be an
endomorphism of an `L`-algebra `B` which acts on `L` by `s`, and let `j : A → B` be injective with
image the fixed ring of `φ`. Then `f` identifies `G(A)` with the group of fixed points of
`γ_σ ∘ 𝒢(φ)` in `𝒢(B)`. -/
theorem range_formPointsHom_eq_map_fixedSubgroup_of_formCocycle
    (hf : (((t.scRootModel ht).baseChange k).baseChange L).IsPinnedIso
      (((t.scRootModel ht).baseChange k).baseChange L) (t.diagramAut ht hσ)
        (f.formCocycle s).asIso)
    {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra L B] [Algebra k B]
    [IsScalarTower k L B] {φ : B →ₐ[k] B} (hφ : ∀ l, φ (algebraMap L B l) = algebraMap L B (s l))
    {j : A →ₐ[k] B} (hj : Function.Injective j) (hfix : {b | φ b = b} = Set.range j) :
    ((_root_.CommHopfAlgCat.ofIso f).formPointsHom j).range =
      (fixedSubgroup ((t.chevalleyGraphAut ht hσ B).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation B).map
          ((t.scChevalleyDatum ht).pointsPresentation B) φ))).map
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv k B).toMonoidHom := by
  obtain ⟨e, he, -⟩ := t.existsUnique_isPinnedIso_diagramAut ht hσ
  refine range_formPointsHom_eq_map_fixedSubgroup f he ?_ hφ hj hfix
  rw [← f.formCocycle_asIso_hom s, hf.eq ((he.baseChange k).baseChange L)]

end Galois

end TauCeti.DynkinType
