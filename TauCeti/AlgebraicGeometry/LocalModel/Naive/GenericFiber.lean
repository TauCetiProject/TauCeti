/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.Naive.BaseChange
public import TauCeti.RingTheory.Grassmannian.Isotypic

import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

/-!
# The generic fibre of a naive local model of EL type

Let `D` be a naive local model datum without duality conditions, coming from an order `O` which acts
on a periodic lattice chain. Suppose that the algebra `O ⊗ ℚ` is simple. Over a field `K` which
splits it, two things happen.

* The algebra becomes a product `∏ i, M_m(K)` of matrix algebras, and the module of the chain
  becomes a sum over `i` of `m` copies of a vector space `W`.
* The inclusions of the lattices become isomorphisms, and in the coordinates of the previous point
  the transitions of the chain are units of the product of matrix algebras.

`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit` records these two properties, over any base
ring, together with the shape `∏ i, det (x i) ^ d i` of the prescribed determinant polynomial. This
is the determinant on a quotient in which the `i`th matrix algebra acts on `m` copies of a space of
dimension `d i`, so the integers `d i` are the type of the minuscule cocharacter.

All the matrix algebras in `IsSplit` have the same size `m` and all their summands have the same
multiplicity space `W`. So data for a semisimple algebra whose simple factors become matrix algebras
of different sizes, or act with different multiplicities, are not covered.

The naive local model of a split datum without forms, with at least one step in the chain and
`m ≥ 1`, is a product of Grassmannians. By Morita equivalence a stable submodule of a step of the
chain is a family of submodules of `W`; the determinant condition says that their quotients have the
ranks `d i`; and the transitions force the families at the different steps to agree. So the naive
local model is the product over `i` of the Grassmannians of quotients of `W` of rank `d i`
(`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit.flagGrassmannianProductIso`). In particular the
determinant condition is what singles out this one product among those with the same total rank.
Here `W` can be any module over any base ring. If `W` is a finite-dimensional vector space over a
field, the product is a partial flag variety of a product of general linear groups if every `d i` is
at most `dim W`, and it is empty otherwise.

If such a datum over `R` becomes split over an `R`-algebra `K`, the fibre product of its naive local
model with `Spec K` is that product of Grassmannians
(`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit.isPullback_flagGrassmannianProduct`).
For `R` a discrete valuation ring and `K` its fraction field, this is the generic fibre.

## Conventions

The Grassmannian of `W` parametrizes *quotients* of rank `d i`, and a point is recorded by its
kernel. This is the convention of the naive local model, whose points are the quotients of the
lattices.

## Main definitions

In the isomorphism below and in the main results the datum has no forms, the chain has at least one
step and `m ≥ 1`.

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit`: split data.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit.flagGrassmannianProductIso`: the naive
  local model of a split datum is a product of Grassmannians.

## Main results

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit.isPoint_iff`: the points of the naive local
  model of a split datum.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit.isPullback_flagGrassmannianProduct`: the
  fibre of a naive local model over an algebra which splits the datum.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), 3.23 and Definition 3.27.
* G. Pappas, M. Rapoport, U. Smithling, *Local models of Shimura varieties, I. Geometry and
  combinatorics*, Handbook of moduli III (2013), for naive local models and their generic fibres.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian MvPolynomial
open scoped Matrix.Module Module.Grassmannian

namespace TauCeti.AlgebraicGeometry.NaiveModelDatum

variable {R M W : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
  {n s : ℕ} {κ τ β m : Type*} [Fintype κ] [Fintype m] [DecidableEq m]

/-- **Split naive local model data.** In the coordinates `e i` of the `i`th step of the chain, the
order acts through a family `ρ` which spans the product of matrix algebras `Fin s → Matrix m m R`,
and the transitions are units of this product. All the factors have the same size `m` and the same
multiplicity space `W`. The chain is connected, and the determinant
polynomial is that of a module on which the `j`th matrix algebra acts as on `m → R ^ d j`.

No condition is imposed on the forms: the results below are for data without forms. -/
structure IsSplit (D : NaiveModelDatum R M n κ τ β) (e : Fin n → M ≃ₗ[R] (Fin s → m → W))
    (ρ : κ → Fin s → Matrix m m R) (d : Fin s → ℕ) : Prop where
  /-- The generators of the order span the whole product of matrix algebras. -/
  span_eq_top : Submodule.span R (Set.range ρ) = ⊤
  /-- The order acts through the product of matrix algebras. -/
  act_apply (i : Fin n) (k : κ) (x : M) : e i (D.act i k x) = ρ k • e i x
  /-- The transitions are given by units of the product of matrix algebras. -/
  exists_unit_trans (a : τ) : ∃ u : (Fin s → Matrix m m R)ˣ, ∀ x,
    e (D.tgt a) (D.trans a x) = (u : Fin s → Matrix m m R) • e (D.src a) x
  /-- Any two steps are joined by transitions. -/
  connected (i j : Fin n) : Relation.EqvGen (fun i j ↦ ∃ a, D.src a = i ∧ D.tgt a = j) i j
  /-- The rank of the quotients. -/
  rank_eq : D.rank = ∑ j, Fintype.card m * d j
  /-- The prescribed determinant polynomial. -/
  detPoly_eq : D.detPoly = ∏ j, (∑ k, (X k : MvPolynomial κ R) • (ρ k j).map C).det ^ d j

namespace IsSplit

variable {D : NaiveModelDatum R M n κ τ β} {e : Fin n → M ≃ₗ[R] (Fin s → m → W)}
  {ρ : κ → Fin s → Matrix m m R} {d : Fin s → ℕ} [IsEmpty β]
  {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The family of isotypic points attached to points of the Grassmannians of `W` satisfies the naive
local model conditions of a split datum. -/
theorem isPoint_isotypicPoint (h : D.IsSplit e ρ d) (P : ∀ j, G(d j, A ⊗[R] W; A)) :
    D.IsPoint fun i ↦ isotypicPoint (e i) h.rank_eq P where
  map_trans_le a :=
    have ⟨_, hu⟩ := h.exists_unit_trans a
    map_toSubmodule_isotypicPoint_le h.rank_eq hu P
  mem_invtSubmodule i := mem_invtSubmodule_isotypicPoint h.rank_eq (h.act_apply i) P
  form_eq_zero := isEmptyElim
  quotientDetPoly_eq i := by
    rw [quotientDetPoly_isotypicPoint h.rank_eq (h.act_apply i), h.detPoly_eq]

/-- **The points of the naive local model of a split datum** without forms, with at least one step
and `m` nonempty, are the families of isotypic points attached to one family of points of the
Grassmannians of `W`, the same for all steps. -/
theorem isPoint_iff [NeZero n] [Nonempty m] (h : D.IsSplit e ρ d)
    (N : Fin n → G(D.rank, A ⊗[R] M; A)) :
    D.IsPoint N ↔ ∃ P : ∀ j, G(d j, A ⊗[R] W; A), N = fun i ↦ isotypicPoint (e i) h.rank_eq P := by
  refine ⟨fun hN ↦ ?_, fun ⟨P, hP⟩ ↦ hP ▸ h.isPoint_isotypicPoint P⟩
  have hP (i : Fin n) : ∃ P, isotypicPoint (e i) h.rank_eq P = N i :=
    (exists_isotypicPoint_eq_iff h.rank_eq (h.act_apply i) h.span_eq_top (N i)).2
      ⟨hN.mem_invtSubmodule i, h.detPoly_eq ▸ hN.quotientDetPoly_eq i⟩
  choose P hP using hP
  have hconst (i j : Fin n) : P i = P j := by
    induction h.connected i j with
    | rel _ _ hij =>
      obtain ⟨a, rfl, rfl⟩ := hij
      obtain ⟨_, hu⟩ := h.exists_unit_trans a
      exact (map_toSubmodule_isotypicPoint_le_iff h.rank_eq hu).1
        (by simpa only [hP] using hN.map_trans_le a)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact ⟨P 0, funext fun i ↦ by rw [← hP i, hconst i 0]⟩

/-- The affine point of the naive local model attached to one of the product of Grassmannians. -/
private noncomputable def point (h : D.IsSplit e ρ d) (A : Type u) [CommRing A] [Algebra R A]
    (g : Spec (.of A) ⟶ (flagGrassmannianProduct R W d).left)
    (hg : g ≫ (flagGrassmannianProduct R W d).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) : Spec (.of A) ⟶ D.scheme.left :=
  (homEquiv.symm ⟨_, h.isPoint_isotypicPoint
    (flagGrassmannianProductHomEquiv (Over.homMk g hg))⟩).left

private theorem point_comp (h : D.IsSplit e ρ d) (A B : Type u) [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (g : Spec (.of A) ⟶ (flagGrassmannianProduct R W d).left) hg hg' :
    h.point B (Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g) hg' =
      Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ h.point A g hg := by
  refine hom_ext ?_ fun i ↦ ?_
  · simp only [point, Category.assoc, Over.w, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  · simp only [point, Category.assoc, homEquiv_symm_apply_schemeπ, ← toSchemeHom_map,
      map_isotypicPoint]
    congr 2
    exact funext fun j ↦ flagGrassmannianProductHomEquiv_apply_of_comp f rfl j

/-- The morphism from the product of the Grassmannians of `W` to the naive local model of a split
datum. -/
private noncomputable def hom (h : D.IsSplit e ρ d) : flagGrassmannianProduct R W d ⟶ D.scheme :=
  Over.homMk (Scheme.homOfAffinePointsOver (flagGrassmannianProduct R W d).hom h.point
    h.point_comp) <|
      Scheme.hom_ext_of_forall_spec_over (flagGrassmannianProduct R W d).hom fun A _ _ g hg ↦ by
        rw [Scheme.comp_homOfAffinePointsOver_assoc _ _ _ _ hg, hg, point, Over.w]
        simp only [Over.mk_hom]

private theorem comp_hom (h : D.IsSplit e ρ d)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagGrassmannianProduct R W d) :
    g ≫ h.hom = homEquiv.symm ⟨_, h.isPoint_isotypicPoint (flagGrassmannianProductHomEquiv g)⟩ :=
  Over.OverMorphism.ext <| (Scheme.comp_homOfAffinePointsOver _ _ _ _ (Over.w g)).trans <| by
    simp only [point, Over.homMk_eta]

private theorem isIso_hom [NeZero n] [Nonempty m] (h : D.IsSplit e ρ d) : IsIso h.hom := by
  refine Scheme.isIso_of_forall_spec_over_bijective h.hom fun A _ _ ↦ ⟨fun g g' hg ↦ ?_, fun g ↦ ?_⟩
  · simp only [comp_hom, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at hg
    exact flagGrassmannianProductHomEquiv.injective
      (isotypicPoint_injective h.rank_eq (congrFun hg 0))
  · obtain ⟨P, hP⟩ := (h.isPoint_iff _).1 (homEquiv g).property
    refine ⟨flagGrassmannianProductHomEquiv.symm P, ?_⟩
    simp only [comp_hom, Equiv.apply_symm_apply, ← hP, Subtype.coe_eta, Equiv.symm_apply_apply]

/-- **The naive local model of a split datum without forms is a product of Grassmannians**, those of
the quotients of `W` of ranks `d j`, if the chain has at least one step and `m` is nonempty. A
family of points of these Grassmannians is sent to its isotypic point in each step of the chain
(`homEquiv_comp_flagGrassmannianProductIso_hom`). -/
noncomputable def flagGrassmannianProductIso [NeZero n] [Nonempty m] (h : D.IsSplit e ρ d) :
    flagGrassmannianProduct R W d ≅ D.scheme :=
  have := h.isIso_hom
  asIso h.hom

/-- **The isomorphism on points.** -/
@[simp]
theorem homEquiv_comp_flagGrassmannianProductIso_hom [NeZero n] [Nonempty m]
    (h : D.IsSplit e ρ d)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagGrassmannianProduct R W d)
    (i : Fin n) :
    (homEquiv (g ≫ h.flagGrassmannianProductIso.hom)).val i =
      isotypicPoint (e i) h.rank_eq (flagGrassmannianProductHomEquiv g) := by
  rw [flagGrassmannianProductIso, asIso_hom, comp_hom, Equiv.apply_symm_apply]

/-- **The fibre of a naive local model over a splitting algebra.** Let `D` be a datum over `R`
without forms, with at least one step and `m` nonempty, whose base change to the `R`-algebra `K` is
split. The fibre product of the naive local model of `D` with `Spec K` over `Spec R` is the product
of the Grassmannians of quotients of the `K`-module `W` of ranks `d j`. -/
theorem isPullback_flagGrassmannianProduct {K : Type u} [CommRing K] [Algebra R K] {W : Type u}
    [AddCommGroup W] [Module K W] {e : Fin n → K ⊗[R] M ≃ₗ[K] (Fin s → m → W)}
    {ρ : κ → Fin s → Matrix m m K} [NeZero n] [Nonempty m]
    (h : (D.baseChange K).IsSplit e ρ d) :
    IsPullback (h.flagGrassmannianProductIso.hom.left ≫ D.baseChangeHom K)
      (flagGrassmannianProduct K W d).hom D.scheme.hom (Spec.algebraMap R K) :=
  (D.isPullback_baseChangeHom K).of_iso
    ((Over.forget _).mapIso h.flagGrassmannianProductIso).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

end IsSplit

end TauCeti.AlgebraicGeometry.NaiveModelDatum
