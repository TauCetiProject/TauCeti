/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Jordan ideals and their orthogonal complements

For a commutative product, a Jordan ideal is a submodule stable under every
left multiplication. Arbitrary intersections preserve this property. Binary sums
preserve it under left distributivity. In a nonunital nonassociative commutative
semiring, arbitrary sums preserve it as well. Every nonzero Jordan ideal that is
Artinian as a module contains a minimal nonzero ideal.

Distinct minimal nonzero Jordan ideals are disjoint and annihilate one another.
In a nonunital nonassociative commutative semiring where only zero has square zero,
these ideals are independent and there are finitely many of them whenever their
sum is finitely generated.

A Jordan ideal with a complementary Jordan ideal annihilates that complement, so a
submodule of it stable under multiplication by its own elements is a Jordan ideal of
the whole algebra (`Submodule.IsJordanIdeal.isJordanIdeal_of_isCompl`).

If left multiplications are self-adjoint for a sesquilinear pairing, the right
orthogonal complement of an ideal or a sum of ideals is an ideal
(`Submodule.IsJordanIdeal.orthogonalBilin` and `Submodule.IsJordanIdeal.orthogonalBilin_sSup`).
For bilinear forms, `Submodule.IsJordanIdeal.orthogonal` and
`Submodule.IsJordanIdeal.orthogonal_sSup` give these results for
`LinearMap.BilinForm.orthogonal`. In finite dimension over a field, an anisotropic
bilinear form with this property ensures that the minimal nonzero ideals span.
Neither symmetry of the form nor the Jordan identity is required.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition III.4.4
  (the decomposition for Euclidean Jordan algebras).
-/

public section

namespace Submodule

section Ideals

variable {R J : Type*} [Semiring R] [AddCommMonoid J] [Module R J] [CommMagma J]

/-- For a commutative product, a Jordan ideal is a submodule stable under
multiplication by any element. -/
structure IsJordanIdeal (I : Submodule R J) : Prop where
  /-- Left multiplication preserves the ideal. -/
  mul_mem_left (x : J) {y : J} : y ∈ I → x * y ∈ I

/-- Right multiplication by any element preserves a Jordan ideal. -/
theorem IsJordanIdeal.mul_mem_right {I : Submodule R J} (hI : I.IsJordanIdeal)
    {x : J} (y : J) (hx : x ∈ I) : x * y ∈ I := by
  rw [mul_comm]
  exact hI.mul_mem_left y hx

/-- A nonzero Jordan ideal with no proper nonzero Jordan subideal. -/
structure IsMinimalNonzeroIdeal (I : Submodule R J) : Prop where
  /-- The submodule is a Jordan ideal. -/
  isJordanIdeal : I.IsJordanIdeal
  /-- The ideal is nonzero. -/
  ne_bot : I ≠ ⊥
  /-- Every Jordan ideal contained in this ideal is zero or the entire ideal. -/
  eq_bot_or_eq {L : Submodule R J} : L.IsJordanIdeal → L ≤ I → L = ⊥ ∨ L = I

/-- A submodule is a Jordan ideal exactly when every left multiplication preserves it. -/
theorem isJordanIdeal_iff {I : Submodule R J} :
    I.IsJordanIdeal ↔ ∀ x, ∀ y ∈ I, x * y ∈ I :=
  ⟨fun h x _ ↦ h.mul_mem_left x, fun h ↦ ⟨fun x {y} ↦ h x y⟩⟩

/-- Minimal nonzero Jordan ideals are precisely the minimal elements among the
nonzero Jordan ideals, ordered by inclusion. -/
theorem isMinimalNonzeroIdeal_iff_minimal {I : Submodule R J} :
    I.IsMinimalNonzeroIdeal ↔ Minimal (fun L : Submodule R J ↦ L.IsJordanIdeal ∧ L ≠ ⊥) I := by
  constructor
  · intro h
    exact ⟨⟨h.isJordanIdeal, h.ne_bot⟩, fun _ hL hle ↦
      ((h.eq_bot_or_eq hL.1 hle).resolve_left hL.2).ge⟩
  · intro h
    exact ⟨h.prop.1, h.prop.2, fun hL hle ↦
      or_iff_not_imp_left.mpr fun hn ↦ h.eq_of_le ⟨hL, hn⟩ hle⟩

/-- The whole module is a Jordan ideal. -/
@[simp]
theorem isJordanIdeal_top : (⊤ : Submodule R J).IsJordanIdeal where
  mul_mem_left _ _ _ := mem_top

/-- The zero submodule cannot be a minimal nonzero Jordan ideal. -/
@[simp]
theorem not_isMinimalNonzeroIdeal_bot : ¬ (⊥ : Submodule R J).IsMinimalNonzeroIdeal :=
  fun h ↦ h.ne_bot rfl

variable {I L : Submodule R J}

/-- The intersection of two Jordan ideals is a Jordan ideal. -/
protected theorem IsJordanIdeal.inf (hI : I.IsJordanIdeal) (hL : L.IsJordanIdeal) :
    (I ⊓ L).IsJordanIdeal where
  mul_mem_left x _ hy := mem_inf.mpr ((mem_inf.mp hy).imp (hI.mul_mem_left x) (hL.mul_mem_left x))

/-- Arbitrary intersections of Jordan ideals are Jordan ideals. -/
protected theorem IsJordanIdeal.iInf {ι : Sort*} {f : ι → Submodule R J}
    (h : ∀ i, (f i).IsJordanIdeal) :
    (⨅ i, f i).IsJordanIdeal where
  mul_mem_left x _ hy := (mem_iInf f).mpr fun i ↦ (h i).mul_mem_left x ((mem_iInf f).mp hy i)

/-- The intersection of a set of Jordan ideals is a Jordan ideal. -/
protected theorem IsJordanIdeal.sInf {S : Set (Submodule R J)} (hS : ∀ I ∈ S, I.IsJordanIdeal) :
    (sInf S).IsJordanIdeal := by
  rw [sInf_eq_iInf']
  exact .iInf fun I ↦ hS I I.property

/-- Every nonzero Jordan ideal that is Artinian as a module contains a minimal nonzero ideal. -/
theorem IsJordanIdeal.exists_isMinimalNonzeroIdeal_le [IsArtinian R I]
    (hI : I.IsJordanIdeal) (hne : I ≠ ⊥) : ∃ L ≤ I, L.IsMinimalNonzeroIdeal := by
  -- Transfer the descending chain condition to the interval for minimal element selection.
  let : WellFoundedLT (Set.Iic I) := I.mapIic.symm.strictMono.wellFoundedLT
  obtain ⟨L, hL⟩ := exists_minimal_of_wellFoundedLT
    (fun N : Set.Iic I ↦ N.val.IsJordanIdeal ∧ N.val ≠ ⊥)
    ⟨⟨I, Set.self_mem_Iic⟩, hI, hne⟩
  have hLI := Set.mem_Iic.mp L.property
  refine ⟨L.val, hLI, isMinimalNonzeroIdeal_iff_minimal.mpr ⟨hL.prop, ?_⟩⟩
  intro N hN hNL
  exact Subtype.coe_le_coe.mpr
    (hL.le_of_le (y := ⟨N, Set.mem_Iic.mpr (hNL.trans hLI)⟩) hN (Subtype.coe_le_coe.mp hNL))

/-- Distinct minimal nonzero Jordan ideals intersect trivially. -/
theorem IsMinimalNonzeroIdeal.disjoint_of_ne (hI : I.IsMinimalNonzeroIdeal)
    (hL : L.IsMinimalNonzeroIdeal) (hne : I ≠ L) : Disjoint I L := by
  rw [disjoint_iff]
  by_contra h
  have hi := hI.isJordanIdeal.inf hL.isJordanIdeal
  exact hne (((hI.eq_bot_or_eq hi inf_le_left).resolve_left h).symm.trans
    ((hL.eq_bot_or_eq hi inf_le_right).resolve_left h))

/-- Elements of disjoint Jordan ideals have zero product. -/
theorem IsJordanIdeal.mul_eq_zero_of_disjoint (hI : I.IsJordanIdeal)
    (hL : L.IsJordanIdeal) (hd : Disjoint I L) {x y : J} (hx : x ∈ I) (hy : y ∈ L) :
    x * y = 0 :=
  disjoint_def.mp hd _ (hI.mul_mem_right y hx) (hL.mul_mem_left x hy)

/-- Under left distributivity the sum of two Jordan ideals is a Jordan ideal. -/
protected theorem IsJordanIdeal.sup [LeftDistribClass J] (hI : I.IsJordanIdeal)
    (hL : L.IsJordanIdeal) : (I ⊔ L).IsJordanIdeal where
  mul_mem_left x _ hy := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hy
    rw [left_distrib]
    exact add_mem_sup (hI.mul_mem_left x ha) (hL.mul_mem_left x hb)

/-- The preimage of a Jordan ideal under a multiplicative linear map is a Jordan ideal. -/
theorem IsJordanIdeal.comap {J' : Type*} [AddCommMonoid J'] [Module R J'] [CommMagma J']
    {I : Submodule R J'} (hI : I.IsJordanIdeal) (f : J →ₗ[R] J')
    (hf : ∀ x y, f (x * y) = f x * f y) : (I.comap f).IsJordanIdeal where
  mul_mem_left x y hy := by
    rw [mem_comap] at hy ⊢
    exact hf x y ▸ hI.mul_mem_left (f x) hy

/-- An isomorphism carries minimal nonzero ideals to minimal nonzero ideals. -/
theorem IsMinimalNonzeroIdeal.comap_equiv {J' : Type*} [AddCommMonoid J'] [Module R J']
    [CommMagma J'] {I : Submodule R J'} (hI : I.IsMinimalNonzeroIdeal)
    (e : J ≃ₗ[R] J') (he : ∀ x y, e (x * y) = e x * e y) :
    (I.comap e.toLinearMap).IsMinimalNonzeroIdeal where
  isJordanIdeal := hI.isJordanIdeal.comap _ he
  ne_bot h := by
    refine hI.ne_bot (map_injective_of_injective (f := e.symm.toLinearMap) e.symm.injective ?_)
    rw [← comap_equiv_eq_map_symm, h, Submodule.map_bot]
  eq_bot_or_eq {L} hL hLI := by
    have hL' := hL.comap e.symm.toLinearMap (MulEquiv.mk e.toEquiv he).symm_map_mul
    have hLL : (L.comap e.symm.toLinearMap).comap e.toLinearMap = L := by ext; simp
    rw [← hLL]
    refine (hI.eq_bot_or_eq hL' fun x hx ↦ ?_).imp (fun h ↦ ?_) fun h ↦ by rw [h]
    · simpa using hLI hx
    · rw [h, comap_equiv_eq_map_symm, Submodule.map_bot]

end Ideals

section Sums

variable {R J : Type*} [Semiring R] [NonUnitalNonAssocCommSemiring J] [Module R J]

/-- The zero submodule is a Jordan ideal. -/
@[simp]
theorem isJordanIdeal_bot : (⊥ : Submodule R J).IsJordanIdeal where
  mul_mem_left x _ hy := by
    rw [(mem_bot R).mp hy, mul_zero]
    exact zero_mem _

/-- The sum of an indexed family of Jordan ideals is a Jordan ideal. -/
protected theorem IsJordanIdeal.iSup {ι : Sort*} {f : ι → Submodule R J}
    (h : ∀ i, (f i).IsJordanIdeal) : (⨆ i, f i).IsJordanIdeal where
  mul_mem_left x _ hy := by
    refine iSup_induction f (motive := fun z ↦ x * z ∈ ⨆ i, f i) hy
      (fun i _ hz ↦ mem_iSup_of_mem i ((h i).mul_mem_left x hz)) ?_ ?_
    · rw [mul_zero]
      exact zero_mem _
    · intro a b ha hb
      rw [mul_add]
      exact add_mem ha hb

/-- The sum of a set of Jordan ideals is a Jordan ideal. -/
protected theorem IsJordanIdeal.sSup {S : Set (Submodule R J)} (hS : ∀ I ∈ S, I.IsJordanIdeal) :
    (sSup S).IsJordanIdeal := by
  rw [sSup_eq_iSup']
  exact .iSup fun I ↦ hS I I.property

/-- If a Jordan ideal `I` has a complementary Jordan ideal, then a submodule of `I` that is
stable under multiplication by the elements of `I` is a Jordan ideal of the whole algebra. -/
theorem IsJordanIdeal.isJordanIdeal_of_isCompl {I T L : Submodule R J}
    (hI : I.IsJordanIdeal) (hT : T.IsJordanIdeal) (hIT : IsCompl I T) (hLI : L ≤ I)
    (hL : ∀ x ∈ I, ∀ y ∈ L, x * y ∈ L) : L.IsJordanIdeal where
  mul_mem_left x y hy := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (hIT.sup_eq_top ▸ mem_top : x ∈ I ⊔ T)
    rw [right_distrib, hT.mul_eq_zero_of_disjoint hI hIT.disjoint.symm hb (hLI hy), add_zero]
    exact hL a ha y hy

end Sums

section Orthogonal

variable {R J M : Type*} [CommSemiring R] [AddCommMonoid J] [Module R J] [CommMagma J]
  [AddCommMonoid M] [Module R M]

/-- The right orthogonal complement of a Jordan ideal is a Jordan ideal whenever
all left multiplications are self-adjoint for the pairing. -/
theorem IsJordanIdeal.orthogonalBilin {I : Submodule R J} (hI : I.IsJordanIdeal)
    {σ : R →+* R} {B : J →ₗ[R] J →ₛₗ[σ] M} (hB : ∀ x y z, B (x * y) z = B y (x * z)) :
    (I.orthogonalBilin B).IsJordanIdeal where
  -- The identity hB x says that left multiplication by x is its own adjoint.
  mul_mem_left x _ hy := LinearMap.IsAdjointPair.apply_mem_orthogonalBilin
    (f := (x * ·)) (g := (x * ·)) (N := I) (N' := I) (hB x) (fun _ ↦ hI.mul_mem_left x) hy

/-- If left multiplications are self-adjoint, the right orthogonal complement of
a sum of Jordan ideals is a Jordan ideal, even without distributivity. -/
theorem IsJordanIdeal.orthogonalBilin_sSup {S : Set (Submodule R J)}
    (hS : ∀ I ∈ S, I.IsJordanIdeal) {σ : R →+* R} {B : J →ₗ[R] J →ₛₗ[σ] M}
    (hB : ∀ x y z, B (x * y) z = B y (x * z)) :
    ((sSup S).orthogonalBilin B).IsJordanIdeal := by
  rw [Submodule.orthogonalBilin_sSup]
  exact .iInf fun I ↦ .iInf fun hI ↦ (hS I hI).orthogonalBilin hB

/-- For a bilinear form making left multiplications self-adjoint, the right
orthogonal complement of a Jordan ideal is a Jordan ideal. -/
theorem IsJordanIdeal.orthogonal {I : Submodule R J} {B : LinearMap.BilinForm R J}
    (hI : I.IsJordanIdeal) (hB : ∀ x y z, B (x * y) z = B y (x * z)) :
    (B.orthogonal I).IsJordanIdeal := by
  rw [LinearMap.BilinForm.orthogonal]
  exact hI.orthogonalBilin hB

/-- For a bilinear form making left multiplications self-adjoint, the right
orthogonal complement of a sum of Jordan ideals is a Jordan ideal. -/
theorem IsJordanIdeal.orthogonal_sSup {S : Set (Submodule R J)} {B : LinearMap.BilinForm R J}
    (hS : ∀ I ∈ S, I.IsJordanIdeal) (hB : ∀ x y z, B (x * y) z = B y (x * z)) :
    (B.orthogonal (sSup S)).IsJordanIdeal := by
  rw [LinearMap.BilinForm.orthogonal]
  exact IsJordanIdeal.orthogonalBilin_sSup hS hB

end Orthogonal

end Submodule

namespace TauCeti.Jordan

/-- The set of minimal nonzero Jordan ideals. -/
def minimalNonzeroIdeals (R J : Type*) [Semiring R] [AddCommMonoid J] [Module R J] [CommMagma J] :
    Set (Submodule R J) := {I | I.IsMinimalNonzeroIdeal}

/-- Membership in the family of minimal nonzero Jordan ideals. -/
@[simp]
theorem mem_minimalNonzeroIdeals {R J : Type*} [Semiring R] [AddCommMonoid J] [Module R J]
    [CommMagma J] {I : Submodule R J} :
    I ∈ minimalNonzeroIdeals R J ↔ I.IsMinimalNonzeroIdeal := Iff.rfl

variable (R : Type*) [Semiring R] {J : Type*}
  [NonUnitalNonAssocCommSemiring J] [Module R J]

/-- In a nonunital nonassociative commutative semiring with no nonzero element of square zero,
the minimal nonzero Jordan ideals are independent. -/
theorem sSupIndep_minimalNonzeroIdeals (hsq : ∀ {x : J}, x * x = 0 → x = 0) :
    sSupIndep (minimalNonzeroIdeals R J) := by
  intro I hI
  rw [mem_minimalNonzeroIdeals] at hI
  refine Submodule.disjoint_def.mpr fun x hx hx' ↦ hsq ?_
  have hzero : Set.EqOn (AddMonoidHom.mulLeft x) (0 : J →+ J)
      ↑(sSup (minimalNonzeroIdeals R J \ {I})) := by
    rw [sSup_eq_iSup']
    apply Submodule.eqOn_iSup_iff.mpr
    intro L y hy
    obtain ⟨hL, hne⟩ := Set.mem_sdiff_singleton.mp L.property
    rw [mem_minimalNonzeroIdeals] at hL
    rw [AddMonoidHom.coe_mulLeft, zero_apply]
    exact hI.isJordanIdeal.mul_eq_zero_of_disjoint hL.isJordanIdeal
      (hI.disjoint_of_ne hL hne.symm) hx hy
  simpa using hzero hx'

/-- In a nonunital nonassociative commutative semiring with no nonzero element of square zero,
there are finitely many minimal nonzero Jordan ideals if their sum is finitely generated. -/
theorem finite_minimalNonzeroIdeals [Module.Finite R ↥(sSup (minimalNonzeroIdeals R J))]
    (hsq : ∀ {x : J}, x * x = 0 → x = 0) :
    (minimalNonzeroIdeals R J).Finite := by
  have hi := (sSupIndep_iff _).mp (sSupIndep_minimalNonzeroIdeals R hsq)
  have hf := hi.finite_ne_bot_of_fg (by
    rw [← sSup_eq_iSup']
    exact Submodule.FG.of_finite)
  rw [← Set.finite_coe_iff, ← Set.finite_univ_iff]
  exact hf.subset fun i _ ↦ (mem_minimalNonzeroIdeals.mp i.property).ne_bot

end TauCeti.Jordan

open Submodule LinearMap.BilinForm TauCeti.Jordan

/-- In finite dimension the minimal nonzero Jordan ideals span whenever the algebra
admits an anisotropic bilinear form making left multiplications self-adjoint. -/
theorem LinearMap.BilinForm.sSup_minimalNonzeroIdeals_eq_top {K J : Type*} [Field K]
    [AddCommMonoid J] [Module K J] [CommMagma J]
    (B : LinearMap.BilinForm K J) [Module.Finite K J]
    (hani : B.toQuadraticMap.Anisotropic) (hB : ∀ x y z, B (x * y) z = B y (x * z)) :
    sSup (minimalNonzeroIdeals K J) = ⊤ := by
  -- The dimension argument uses additive inverses from K, keeping the original addition.
  let : AddCommGroup J := Module.addCommMonoidToAddCommGroup K
  let U := sSup (minimalNonzeroIdeals K J)
  have ho : (B.orthogonal U).IsJordanIdeal :=
    IsJordanIdeal.orthogonal_sSup (fun _ hI ↦ (mem_minimalNonzeroIdeals.mp hI).isJordanIdeal) hB
  have hz : B.orthogonal U = ⊥ := by
    by_contra h
    obtain ⟨I, hle, hI⟩ := ho.exists_isMinimalNonzeroIdeal_le h
    exact hI.ne_bot (eq_bot_of_le_orthogonal hani
      (hle.trans (orthogonal_le (le_sSup (mem_minimalNonzeroIdeals.mpr hI)))))
  refine Submodule.eq_top_of_finrank_eq (U.finrank_le.antisymm ?_)
  have hd := B.finrank_le_finrank_add_finrank_orthogonal U
  rwa [hz, finrank_bot, add_zero] at hd
