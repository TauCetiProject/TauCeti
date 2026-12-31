/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation

/-!
# Inner twists of affine groups

Let `G` and `G'` be affine groups over a commutative ring `k`, and let `L` be a commutative
`k`-algebra, for instance an algebraic closure of a field `k`. An isomorphism `ψ : G_L ≃ G'_L` is
an *inner twist* if it is Galois-equivariant up to inner automorphisms: for every automorphism `σ`
of `L` over `k` there is a point `g ∈ G(L)` with `σ(ψ) = ψ ∘ Ad(g)`. The predicate
`TauCeti.GaloisPoints.IsInnerTwist` only asserts that the points `g` exist. They need not form a
cocycle, as they are determined by `ψ` only up to the center, whereas pure and rigid inner twists
(`TauCeti.PureInnerTwist` and `TauCeti.RigidInnerTwist`) contain a choice of a cocycle.

If `L` is a Galois extension of a field `k`, then an inner twist makes `G'` an inner form of `G`. If
moreover `L` is an algebraic closure of `k`, so that `k` is perfect, and `G` is of finite type, then
this is the usual definition, because every `L`-point of `G` modulo its center lifts to `G(L)`. For
other `L`, an inner automorphism of `G_L` can fail to come from a point of `G(L)`. If `L` is not a
Galois extension of `k`, then the predicate is only the condition above: `L` can have few
automorphisms over `k`, and `G'` need not be an inner form of `G`.

Affine groups are represented by their coordinate Hopf algebras, so `ψ` is given by its coordinate
map `e`, from the coordinate algebra of `G'_L` to that of `G_L`.

## Main definitions

* `TauCeti.GaloisPoints.IsInnerTwist`: an isomorphism over `L` is an inner twist.

## Main results

* `TauCeti.GaloisPoints.isInnerTwist_refl`, `TauCeti.GaloisPoints.IsInnerTwist.symm` and
  `TauCeti.GaloisPoints.IsInnerTwist.trans`: inner twists form a groupoid.
* `TauCeti.GaloisPoints.isInnerTwist_conjIso`: conjugation by a point of `G(L)` is an inner twist.
* `TauCeti.GaloisPoints.isInnerTwist_baseChangeFunctor_mapIso`: isomorphisms over `k` are inner
  twists.
* `TauCeti.GaloisPoints.isInnerTwist_iff_formCocycle_mem`: an isomorphism is an inner twist exactly
  when its cocycle takes values in the group of the automorphisms `Ad(g)` with `g ∈ G(L)`.
* `TauCeti.GaloisPoints.isInnerTwist_trans_symm_iff`: for two forms of `G`, given by isomorphisms
  over `L`, the resulting isomorphism between them is an inner twist exactly when their cocycles
  agree pointwise modulo the automorphisms `Ad(g)` with `g ∈ G(L)`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory

namespace TauCeti.GaloisPoints

universe u

open TauCeti.CommHopfAlgCat

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
  {H H' H'' : _root_.CommHopfAlgCat.{u} k}

/-- An isomorphism `ψ : G_L ≅ G'_L`, with coordinate map `e`, is an **inner twist** if for every
automorphism `σ` of `L` over `k` there is a point `g ∈ G(L)` with `σ(ψ) = ψ ∘ Ad(g)`. -/
def IsInnerTwist (e : baseChange (K := L) H' ≅ baseChange (K := L) H) : Prop :=
  ∀ σ : L ≃ₐ[k] L, ∃ g : GaloisPoints k H L,
    e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom

variable {e : baseChange (K := L) H' ≅ baseChange (K := L) H}
  {e' : baseChange (K := L) H'' ≅ baseChange (K := L) H'}

/-- An isomorphism is an inner twist exactly when, for every `σ`, it satisfies `σ(ψ) = ψ ∘ Ad(g)`
for some point `g`. The equation is stated in coordinates. -/
theorem isInnerTwist_iff : IsInnerTwist e ↔ ∀ σ : L ≃ₐ[k] L, ∃ g : GaloisPoints k H L,
    e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom :=
  Iff.rfl

variable (L H) in
/-- The identity is an inner twist. -/
theorem isInnerTwist_refl : IsInnerTwist (Iso.refl (baseChange (K := L) H)) := fun _ ↦
  ⟨1, scalarConj_refl_hom_of_conjIso_eq_refl conjIso_one⟩

/-- An isomorphism defined over `k` is an inner twist: it commutes with every automorphism of `L`
over `k`. -/
theorem isInnerTwist_baseChangeFunctor_mapIso (φ : H' ≅ H) :
    IsInnerTwist ((baseChangeFunctor (K := L)).mapIso φ) := fun σ ↦ ⟨1, by
  simp only [conjIso_one, Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, hom_baseChangeMap,
    BialgHom.scalarConj_baseChange]⟩

/-- The inverse of an inner twist is an inner twist. -/
theorem IsInnerTwist.symm (h : IsInnerTwist e) : IsInnerTwist e.symm := fun σ ↦ by
  obtain ⟨g, hg⟩ := h σ
  refine ⟨mapOver e.hom g⁻¹, ?_⟩
  have h₁ := conjIso_hom_comp_scalarConj_inv hg
  have h₂ := conjIso_mapOver_hom_comp e.inv (mapOver e.hom g⁻¹)
  rw [mapOver_inv_mapOver_hom, conjIso_inv, Iso.symm_hom] at h₂
  rw [Iso.symm_hom, ← h₂, ← (Iso.eq_inv_comp _).mpr h₁, _root_.CommHopfAlgCat.hom_ofHom]

/-- Inner twists compose. -/
theorem IsInnerTwist.trans (h : IsInnerTwist e) (h' : IsInnerTwist e') :
    IsInnerTwist (e' ≪≫ e) := fun σ ↦ by
  obtain ⟨g, hg⟩ := h σ
  obtain ⟨g', hg'⟩ := h' σ
  refine ⟨mapOver e.inv g' * g, ?_⟩
  have h₂ := conjIso_mapOver_hom_comp e.hom (mapOver e.inv g')
  rw [mapOver_hom_mapOver_inv] at h₂
  have h₃ : (e' ≪≫ e).hom ≫ (conjIso (mapOver e.inv g' * g)).hom =
      (e'.hom ≫ (conjIso g').hom) ≫ (e.hom ≫ (conjIso g).hom) := by
    simp only [conjIso_mul, Iso.trans_hom, Category.assoc, reassoc_of% h₂]
  rw [h₃, _root_.CommHopfAlgCat.hom_comp, ← hg, ← hg', ← BialgHom.scalarConj_comp,
    ← _root_.CommHopfAlgCat.hom_comp, Iso.trans_hom]

/-- Conjugation by a point `g ∈ G(L)` is an inner twist of `G` with itself. -/
theorem isInnerTwist_conjIso (g : GaloisPoints k H L) : IsInnerTwist (conjIso g) := fun σ ↦ by
  have h := scalarConj_trans_conjIso (scalarConj_refl_hom_of_conjIso_eq_refl (σ := σ) conjIso_one) g
  rw [Iso.refl_trans] at h
  exact ⟨_, h⟩

section Field

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [Algebra.IsIntegral k L]
  {H H₁ H₂ : _root_.CommHopfAlgCat.{u} k} {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
  {f : baseChange (K := L) H₂ ≅ baseChange (K := L) H}

/-- For an integral extension of fields, an isomorphism is an inner twist exactly when its cocycle
takes values in the group of the automorphisms `Ad(g)` of `G_L` with `g ∈ G(L)`. -/
theorem isInnerTwist_iff_formCocycle_mem :
    IsInnerTwist e ↔ ∀ σ, e.formCocycle σ ∈ (baseChange (K := L) H).innerAut.range := by
  refine forall_congr' fun σ ↦ ?_
  rw [← inv_mem_iff, mem_range_innerAut_iff]
  refine exists_congr fun g ↦ ?_
  rw [Aut.inv_asIso, Iso.ext_iff, Iso.symm_hom, Iso.formCocycle_asIso_inv,
    inv_comp_scalarConj_eq_conjIso_iff]

/-- Let two forms of an affine group `G` be given by isomorphisms over `L`. The isomorphism between
the forms that these determine is an inner twist exactly when, for every `σ`, the values of the two
cocycles at `σ` agree modulo the automorphisms `Ad(g)` of `G_L` with `g ∈ G(L)`. -/
theorem isInnerTwist_trans_symm_iff :
    IsInnerTwist (e ≪≫ f.symm) ↔ ∀ σ, e.formCocycle σ * (f.formCocycle σ)⁻¹ ∈
      (baseChange (K := L) H).innerAut.range :=
  isInnerTwist_iff_formCocycle_mem.trans <| forall_congr' fun σ ↦ by
    rw [Iso.formCocycle_trans_symm, Iso.conjAut_mem_range_innerAut_iff]

end Field

end TauCeti.GaloisPoints
