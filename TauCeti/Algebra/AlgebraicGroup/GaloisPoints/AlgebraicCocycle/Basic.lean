/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.AlgebraicCocycle

/-!
# Basic algebraic cocycles

Let `1 → Lˣ → E → Gal(L/k) → 1` be an extension of groups and let `G` be an affine group over `k`.
An algebraic 1-cocycle `(ν, x)` of `E` in `G(L)` is basic if its cocharacter `ν` factors through the
center of `G_L`. Then `ν` is unchanged by conjugation, so it depends only on the class of `(ν, x)`,
and the relation `Ad(x(w)) ∘ σ(ν) = ν` says that `ν` is invariant under `Gal(L/k)`.

For the Weil group of `ℝ` the basic classes are the basic subset of Kottwitz's set `B(ℝ, G)`.

## Main definitions

* `TauCeti.AlgebraicCocycle.IsBasic`: the cocharacter is central.
* `TauCeti.AlgebraicH1.basic`: the set of classes of basic algebraic 1-cocycles.

## Main results

* `TauCeti.AlgebraicCocycle.isBasic_iff_forall_mem_centerDefiningIdeal`: the cocharacter of a basic
  algebraic 1-cocycle factors through the center.
* `TauCeti.AlgebraicCocycle.IsBasic.scalarConjCocharacter_cocharacter`: it is invariant under
  `Gal(L/k)`.
* `TauCeti.AlgebraicCocycle.IsBasic.cocharacter_eq_of_ofHom_eq`: it is determined by the Newton
  point.
* `TauCeti.AlgebraicH1.basic_eq_univ`: every class is basic if `G` is commutative.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §2.6 and §10.2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints Cocharacter CocharacterClass

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {E : Type*} [Group E]
  {S : GroupExtension Lˣ E (L ≃ₐ[k] L)} {H : _root_.CommHopfAlgCat.{u} k}

namespace AlgebraicCocycle

/-- An algebraic 1-cocycle `(ν, x)` is **basic** if the cocharacter `ν` is central: as a point of
`G_L` with values in `L[T;T⁻¹]` it commutes with all points. -/
def IsBasic (b : AlgebraicCocycle S H) : Prop :=
  HopfAlgebra.IsCentralPoint
    (WithConv.toConv (b.cocharacter.hom : baseChange (K := L) H →ₐ[L] LaurentPolynomial L))

theorem isBasic_def {b : AlgebraicCocycle S H} :
    b.IsBasic ↔ HopfAlgebra.IsCentralPoint
      (WithConv.toConv (b.cocharacter.hom : baseChange (K := L) H →ₐ[L] LaurentPolynomial L)) :=
  Iff.rfl

/-- An algebraic 1-cocycle is basic exactly when its cocharacter factors through the center. -/
theorem isBasic_iff_forall_mem_centerDefiningIdeal [Module.Projective L (baseChange (K := L) H)]
    {b : AlgebraicCocycle S H} :
    b.IsBasic ↔ ∀ x ∈ centerDefiningIdeal (baseChange (K := L) H), b.cocharacter.hom x = 0 := by
  rw [isBasic_def, ← mem_centerPointsSubgroup_iff _ (CommAlgCat.of L (LaurentPolynomial L)),
    mem_quotientPointsSubgroup_iff_toIdeal_le_ker]
  -- Containment in the kernel is the pointwise statement by definition.
  exact Iff.rfl

/-- Conjugation does not change the cocharacter of a basic algebraic 1-cocycle. -/
theorem IsBasic.conjIso_hom_comp {b : AlgebraicCocycle S H} (hb : b.IsBasic)
    (g : GaloisPoints k H L) : (conjIso g).hom ≫ b.cocharacter = b.cocharacter := by
  rw [conjIso_def, ← _root_.CommHopfAlgCat.smul_hom_def]
  apply (b.cocharacter.mem_stabilizer_iff_commute_universal _).mpr
  rw [BialgHom.mapDomain_apply, AlgHom.id_comp]
  exact (hb.commute _).symm

/-- The transform of an algebraic 1-cocycle by a point of `G(L)` is basic exactly when the
algebraic 1-cocycle is basic. -/
@[simp]
theorem isBasic_smul_iff {g : GaloisPoints k H L} {b : AlgebraicCocycle S H} :
    (g • b).IsBasic ↔ b.IsBasic := by
  have key {b : AlgebraicCocycle S H} (hb : b.IsBasic) (g : GaloisPoints k H L) :
      (g • b).IsBasic := by
    rwa [isBasic_def, smul_cocharacter, hb.conjIso_hom_comp]
  exact ⟨fun h ↦ inv_smul_smul g b ▸ key h g⁻¹, fun h ↦ key h g⟩

/-- The cocharacter of a basic algebraic 1-cocycle is invariant under `Gal(L/k)`. -/
theorem IsBasic.scalarConjCocharacter_cocharacter {b : AlgebraicCocycle S H} (hb : b.IsBasic)
    (σ : L ≃ₐ[k] L) : scalarConjCocharacter σ b.cocharacter = b.cocharacter := by
  obtain ⟨w, rfl⟩ := S.rightHom_surjective σ
  rw [← cancel_epi (conjIso (b.cocycle w)).hom, b.conjIso_cocycle_comp, hb.conjIso_hom_comp]

/-- The cocharacter of a basic algebraic 1-cocycle is determined by its conjugacy class. -/
theorem IsBasic.cocharacter_eq_of_ofHom_eq {b c : AlgebraicCocycle S H} (hb : b.IsBasic)
    (h : ofHom b.cocharacter = ofHom c.cocharacter) : b.cocharacter = c.cocharacter := by
  obtain ⟨g, hg⟩ := ofHom_eq_ofHom_iff.mp h
  obtain ⟨g, rfl⟩ := (baseChangeEquiv k L H).surjective g
  have hb' := hb.conjIso_hom_comp g
  rw [conjIso_def] at hb'
  exact hb'.symm.trans ((_root_.CommHopfAlgCat.smul_hom_def _ _).symm.trans hg)

/-- Every algebraic 1-cocycle in a commutative affine group is basic. -/
theorem isBasic_of_isCocomm [Coalgebra.IsCocomm k H] (b : AlgebraicCocycle S H) : b.IsBasic :=
  HopfAlgebra.isCentralPoint_of_isCocomm _

end AlgebraicCocycle

namespace AlgebraicH1

variable (S H) in
/-- The **basic subset** of `H¹_alg(E, G(L))`: the classes of the basic algebraic 1-cocycles. -/
def basic : Set (AlgebraicH1 S H) :=
  {c | lift AlgebraicCocycle.IsBasic (fun _ _ ↦ propext AlgebraicCocycle.isBasic_smul_iff) c}

@[simp]
theorem mk_mem_basic_iff {b : AlgebraicCocycle S H} : mk b ∈ basic S H ↔ b.IsBasic :=
  iff_of_eq (lift_mk _ _ b)

/-- Every class is basic if the affine group is commutative. -/
@[simp]
theorem basic_eq_univ [Coalgebra.IsCocomm k H] : basic S H = Set.univ := by
  refine Set.eq_univ_of_forall fun c ↦ ?_
  induction c using induction_on with | h b =>
  exact mk_mem_basic_iff.mpr b.isBasic_of_isCocomm

end AlgebraicH1

end TauCeti
