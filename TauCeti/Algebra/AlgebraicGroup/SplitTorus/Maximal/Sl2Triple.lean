/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent.Vector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Coroot
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Reflection
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.Lie.Sl2.BaseChange

/-!
# `sl₂`-triples of root vectors of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a field of
characteristic zero. Let `(h, x, y)` be an `sl₂`-triple in `Lie G` with `x` of weight `α` and `y` of
weight `-α`. It integrates to a homomorphism `SL₂ → G`. The vector `h` acts semisimply in every
representation and is fixed by `T`, so it is tangent to `T` by maximality. Hence the restriction of
the homomorphism to the diagonal torus is a cocharacter of `T`. It is the coroot of `α`, and the
image of `[[0, -1], [1, 0]]` represents the reflection.

The homomorphism takes values in the centralizer `Z_G(ker α)`, because its differential does and
`SL₂` is connected.

The field need not be algebraically closed, and `G` need not be reductive.

## Main results

* `TauCeti.SplitMaximalTorus.mem_range_tangentVector_of_isSl2Triple`: the semisimple element of an
  `sl₂`-triple is tangent to `T` if it has weight zero.
* `TauCeti.SplitMaximalTorus.exists_isCoroot_of_isSl2Triple`: the semisimple element of an
  `sl₂`-triple of root vectors is the tangent vector of a coroot, and the cocharacter of the triple
  is this coroot.
* `TauCeti.SplitMaximalTorus.IsCoroot.eq_tangentVector_of_isSl2Triple`: for a given coroot, the
  semisimple element of such a triple is its tangent vector.
* `TauCeti.SplitMaximalTorus.exists_mkQuotient_comp_eq_sl2CoordinateMap`: the homomorphism of an
  `sl₂`-triple of root vectors takes values in `Z_G(ker α)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., §13.18.
* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, Section 4.2.
-/

public section

open CategoryTheory Module Multiplicative TauCeti
open scoped TensorProduct

universe u

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ} {α : ULift.{u} (Fin r) →₀ ℤ}

/-- The semisimple element of an `sl₂`-triple, if it has weight zero for a split maximal torus, is
tangent to the torus, over an algebraically closed field. -/
private theorem mem_lieSubalgebra_of_isSl2Triple_of_isAlgClosed [IsAlgClosed k]
    (T : SplitMaximalTorus k H r) {h x y : Dual k (Bialgebra.CotangentSpace k H)}
    (t : IsSl2Triple h x y) (hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    Derivation.cotangentLinearEquiv (B := k) h ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  refine T.mem_lieSubalgebra_of_isSemisimple_differential V hV hh ?_
  -- `h` is the tangent vector of the cocharacter of the triple, so it acts semisimply.
  have t' := t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  have he : (e.symm.toBialgHom.comp e.toBialgHom).comp t'.cocharacter = t'.cocharacter :=
    by rw [BialgEquiv.symm_comp, BialgHom.id_comp]
  rw [← Derivation.cotangentDualLieEquiv_apply, ← t'.derivationComp_cocharacter_unit, ← he,
    BialgHom.comp_assoc, derivationComp_comp, LinearMap.comp_apply]
  exact DiagonalizableGroup.isSemisimple_differential V (e.toBialgHom.comp t'.cocharacter) _

/-- **The semisimple element of an `sl₂`-triple, if it has weight zero for a split maximal torus, is
tangent to the torus.** -/
theorem mem_range_tangentVector_of_isSl2Triple (T : SplitMaximalTorus k H r)
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    h ∈ LinearMap.range (BialgHom.tangentVector
      (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom) := by
  rw [BialgHom.mem_range_tangentVector_iff]
  suffices hT : Derivation.cotangentLinearEquiv (B := k) h ∈
      T.definingIdeal.lieSubalgebra (B := k) by
    rw [lieSubalgebra_definingIdeal, LieHom.mem_range] at hT
    simpa only [derivationCompLieHom_apply] using hT
  let K := AlgebraicClosure k
  have tK := (t.baseChange (A := K) fun h₀ ↦ t.h_ne_zero <|
    (Derivation.cotangentDualBaseChangeEquiv_one_tmul_eq_zero_iff ..).mp
      (h₀ ▸ map_zero (Derivation.cotangentDualBaseChangeEquiv k K H))).mapLieEquiv
        (Derivation.cotangentDualBaseChangeLieEquiv k K H)
  simp only [Derivation.cotangentDualBaseChangeLieEquiv_apply] at tK
  have hK := (T.baseChange K).mem_lieSubalgebra_of_isSl2Triple_of_isAlgClosed tK
    (T.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace K hh 1)
  rw [definingIdeal_baseChange] at hK
  open _root_.TauCeti.CommHopfAlgCat in
  exact (cotangentDualBaseChangeEquiv_one_tmul_mem_lieSubalgebra_baseChangeHopfIdeal_iff
    T.definingIdeal h).mp hK

/-- **The coroot of an `sl₂`-triple of root vectors.** Let `(h, x, y)` be an `sl₂`-triple in the Lie
algebra of an affine group such that `x` has weight `α` and `y` has weight `-α` for a split maximal
torus `T`. Then `α` has a coroot `β`, the vector `h` is the tangent vector of `β`, and `β` is the
cocharacter of the triple. -/
theorem exists_isCoroot_of_isSl2Triple (T : SplitMaximalTorus k H r)
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (-α))) :
    ∃ β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ, T.IsCoroot α β ∧
      h = BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
        (Algebra.linearMap ℤ k ∘ₗ β) ∧
      T.coordinateMap.hom.cocharacter β.toAddMonoidHom.toMultiplicative =
        (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))).cocharacter := by
  obtain ⟨c, rfl⟩ := T.mem_range_tangentVector_of_isSl2Triple t
    (t.lie_e_f ▸ Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy)
  have t' := t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))
  simp only [Derivation.cotangentDualLieEquiv_apply] at t'
  obtain ⟨β, hβ, rfl, hc⟩ := t'.exists_cocharacter_eq_cocharacter
    (X := ULift.{u} (Fin r) →₀ ℤ) T.surjective hx
  refine ⟨β, ⟨hβ, _, t'.conjugatesBy_weylPoint (X := ULift.{u} (Fin r) →₀ ℤ) hβ hx hy⟩, rfl,
    hc.trans ?_⟩
  congr 1 <;> simp

/-- **The semisimple element of an `sl₂`-triple of root vectors is the coroot.** Let `(h, x, y)` be
an `sl₂`-triple such that `x` has weight `α` and `y` has weight `-α` for a split maximal torus `T`,
and let `β` be the coroot of `α`. Then `h` is the vector of `Lie T` that differentiates each
character `χ` to `⟨χ, β⟩`. -/
theorem IsCoroot.eq_tangentVector_of_isSl2Triple {T : SplitMaximalTorus k H r}
    {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ} (hβ : T.IsCoroot α β)
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (-α))) :
    h = BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
      (Algebra.linearMap ℤ k ∘ₗ β) := by
  obtain ⟨β', hβ', rfl, -⟩ := T.exists_isCoroot_of_isSl2Triple t hx hy
  rw [hβ.unique hβ']

/-- **The homomorphism `SL₂ → G` of an `sl₂`-triple of weight vectors** of weights `0`, `α` and `-α`
for a split maximal torus takes values in the centralizer `Z_G(ker α)`. -/
theorem exists_mkQuotient_comp_eq_sl2CoordinateMap (T : SplitMaximalTorus k H r)
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (-α))) :
    ∃ φ : CommHopfAlgCat.quotient H (T.centralizerKerHopfIdeal α) ⟶
        SpecialLinear.coordinateHopfAlgebra k 2,
      CommHopfAlgCat.mkQuotient H (T.centralizerKerHopfIdeal α) ≫ φ =
        (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))).sl2CoordinateMap := by
  refine (HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le
    (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2)
    (T.centralizerKerHopfIdeal α) _).mpr ?_
  have hmem {z} (n : ℤ)
      (hz : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (n • α))) :
      Derivation.cotangentDualLieEquiv (R := k) (H := H) z ∈
        (T.centralizerKerHopfIdeal α).lieSubalgebra (B := k) := by
    rw [Derivation.cotangentDualLieEquiv_apply,
      T.cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff]
    exact Submodule.mem_iSup_of_mem n hz
  have hx' := hmem 1 (by rwa [one_smul])
  have hy' := hmem (-1) (by rwa [neg_smul, one_smul])
  have hh' : Derivation.cotangentDualLieEquiv (R := k) (H := H) h ∈
      (T.centralizerKerHopfIdeal α).lieSubalgebra (B := k) := by
    rw [← t.lie_e_f, LieEquiv.map_lie]
    exact LieSubalgebra.lie_mem _ hx' hy'
  intro z hz
  obtain ⟨d, rfl⟩ := (LieHom.mem_range _ _).mp hz
  rw [derivationCompLieHom_apply, IsSl2Triple.derivationComp_sl2CoordinateMap,
    IsSl2TripleOrZero.toLieHom_apply]
  exact add_mem (add_mem (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hy'))
    (Submodule.smul_mem _ _ hh')

end TauCeti.SplitMaximalTorus
