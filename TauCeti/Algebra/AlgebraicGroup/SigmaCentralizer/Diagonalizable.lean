/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Commute
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Group.FreeAbelianCharacter

/-!
# Diagonalizable subgroups of the `σ`-centralizer

Let `G = Spec H` be an affine group over a field `K`, let `σ` be an endomorphism of a field
extension `L` of `K` whose fixed field is `K`, and let `b ∈ G(L)`. This file compares the closed
diagonalizable subgroups of the `σ`-centralizer `J_b`
(`TauCeti.CommHopfAlgCat.twistedCentralizer`) with those of `G`.

Let `D(X)` be a closed diagonalizable subgroup of `J_b`. The composite `D(X)_L → (J_b)_L → G_L` is a
closed immersion, and its weight spaces in `L ⊗[K] V`, for a representation `V` of `G`, are stable
under the `σ`-semilinear map `b σ` (`TauCeti.Comodule.semilinearEndOfPoint`).

Conversely, a closed subgroup of `G` that commutes with `b` is a closed subgroup of `J_b`
(`TauCeti.CommHopfAlgCat.twistedCentralizerHomOfCommute_surjective`). For `G = GL_n` this applies to
a block diagonal matrix `b` and to the torus of block scalar matrices.

## Main declarations

* `TauCeti.CommHopfAlgCat.surjective_monoidAlgebraBaseChange_comp_toBaseChangeTwistedCentralizer`:
  the composite `D(X)_L → (J_b)_L → G_L` is a closed immersion.
* `TauCeti.CommHopfAlgCat.semilinearEndOfPoint_mem_weightSpace_monoidAlgebraBaseChange`: its weight
  spaces are stable under `b σ`.
* `TauCeti.CommHopfAlgCat.finrank_additive_le_ncard_weightSpace_monoidAlgebraBaseChange`: the rank
  of `D(X)` is at most the number of these weight spaces that are nonzero, if `V` is faithful.
* `TauCeti.GeneralLinear.surjective_twistedCentralizerHomOfCommute_of_blockDiagonal`: for a block
  diagonal matrix `b`, the torus of block scalar matrices is a closed subgroup of `J_b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), 1.12.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u

attribute [local instance] TauCeti.Comodule.baseChange

namespace TauCeti.DiagonalizableGroup

/-- Let `ν : D(X) → G` be a morphism over `L`, given by a point `g` of `G` over `L[X]`, and let
`b ∈ G(L)` with `g b = b σ(g)`. Then the weight spaces of `D(X)` in `L ⊗[E] V` are stable under the
`σ`-semilinear map `b σ`. -/
theorem semilinearEndOfPoint_mem_weightSpace {E L H X V : Type*} [CommSemiring E] [CommSemiring L]
    [Algebra E L] [Semiring H] [Bialgebra E H] [CommMonoid X] [AddCommMonoid V] [Module E V]
    [Comodule E H V] {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)}
    {ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X} {g : WithConv (H →ₐ[E] MonoidAlgebra L X)}
    (hg : AlgHom.liftEquiv E L H _ g.ofConv = ν.toAlgHom)
    (hgb : g * AlgHom.mapValue (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)) b =
      AlgHom.mapValue (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)) b *
        AlgHom.mapValue (MonoidAlgebra.mapAlgHom X σ) g) {x : X} {v : L ⊗[E] V}
    (hv : v ∈ weightSpace (L ⊗[E] V) ν.toCoalgHom x) :
    Comodule.semilinearEndOfPoint V σ b v ∈ weightSpace (L ⊗[E] V) ν.toCoalgHom x := by
  have hσ : (MonoidAlgebra.mapAlgHom X σ).comp (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)) =
      (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)).comp σ := by
    ext a
    simp
  rw [mem_weightSpace_iff_endOfPoint, ← hg,
    Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff] at hv ⊢
  rw [Comodule.rTensor_semilinearEndOfPoint _ hσ, ← Comodule.semilinearEndOfPoint_convMul, hgb,
    Comodule.semilinearEndOfPoint_convMul_mapValue, hv, map_smulₛₗ]
  simp

end TauCeti.DiagonalizableGroup

namespace TauCeti.CommHopfAlgCat

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (H →ₐ[K] L)}

/-- Over `L`, a closed diagonalizable subgroup `D(X)` of `J_b` is a closed subgroup of `G`: the
composite `D(X)_L → (J_b)_L → G_L` is a closed immersion. -/
theorem surjective_monoidAlgebraBaseChange_comp_toBaseChangeTwistedCentralizer {X : Type*}
    [CommGroup X] {φ : twistedCentralizer hσ b →ₐc[K] MonoidAlgebra K X}
    (hφ : Function.Surjective φ) :
    Function.Surjective
      ((φ.monoidAlgebraBaseChange L).comp (toBaseChangeTwistedCentralizer hσ b).hom) :=
  (BialgHom.monoidAlgebraBaseChange_surjective L hφ).comp
    (toBaseChangeTwistedCentralizer_surjective hσ b)

/-- **Diagonalizable subgroups of the `σ`-centralizer.** Let `φ` be the coordinate map of a
homomorphism `D(X) → J_b`. For every representation `V` of `G`, the weight spaces in `L ⊗[K] V` of
the composite `D(X)_L → (J_b)_L → G_L` are stable under the `σ`-semilinear map `b σ`. -/
theorem semilinearEndOfPoint_mem_weightSpace_monoidAlgebraBaseChange {X : Type*} [CommGroup X]
    (φ : twistedCentralizer hσ b →ₐc[K] MonoidAlgebra K X) {V : Type u} [AddCommMonoid V]
    [Module K V] [Comodule K H V] {x : X} {v : L ⊗[K] V}
    (hv : v ∈ DiagonalizableGroup.weightSpace (L ⊗[K] V)
      ((φ.monoidAlgebraBaseChange L).comp (toBaseChangeTwistedCentralizer hσ b).hom).toCoalgHom
        x) :
    Comodule.semilinearEndOfPoint V σ b v ∈ DiagonalizableGroup.weightSpace (L ⊗[K] V)
      ((φ.monoidAlgebraBaseChange L).comp (toBaseChangeTwistedCentralizer hσ b).hom).toCoalgHom
        x := by
  obtain ⟨θ, hθ⟩ : ∃ θ : MonoidAlgebra K X ⊗[K] L →ₐ[K] MonoidAlgebra L X,
      ∀ z, θ z = MonoidAlgebra.scalarTensorEquiv K L (Algebra.TensorProduct.comm K _ L z) :=
    ⟨((MonoidAlgebra.scalarTensorEquiv K L (M := X)).toAlgHom.restrictScalars K).comp
      (Algebra.TensorProduct.comm K _ L).toAlgHom, fun _ ↦ rfl⟩
  have hg := AlgHom.mapValue_map_mem_twistedCentralizerBaseChange σ (ψ := .id K L) (σ' := σ)
    ((AlgHom.id_comp σ).trans (AlgHom.comp_id σ).symm)
    (φ : twistedCentralizer hσ b →ₐ[K] MonoidAlgebra K X) (twistedCentralizerPoint_mem hσ b)
  rw [AlgHom.mapValue_id, MonoidHom.id_apply] at hg
  refine DiagonalizableGroup.semilinearEndOfPoint_mem_weightSpace
    (g := AlgHom.mapValue θ (AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L))
      (twistedCentralizerPoint hσ b))) ?_ ?_ hv
  · have hφ (z : L ⊗[K] twistedCentralizer hσ b) : φ.monoidAlgebraBaseChange L z =
        MonoidAlgebra.scalarTensorEquiv K L
          (Algebra.TensorProduct.map (.id K L) (φ : twistedCentralizer hσ b →ₐ[K] _) z) := by
      induction z with
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul l j => simp
    refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_)
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.liftEquiv_tmul, one_smul,
      AlgHom.mapValue_apply, ofConv_toConv, hθ, Algebra.TensorProduct.comm_comp_map_apply,
      BialgHom.coe_toAlgHom, BialgHom.comp_apply, hφ]
    rw [(toBaseChangeTwistedCentralizer_tmul hσ b 1 h).trans (one_smul L _)]
  · generalize AlgHom.mapValue (Algebra.TensorProduct.map
      (φ : twistedCentralizer hσ b →ₐ[K] MonoidAlgebra K X) (.id K L))
        (twistedCentralizerPoint hσ b) = g at hg ⊢
    have h1 : θ.comp Algebra.TensorProduct.includeRight =
        IsScalarTower.toAlgHom K L (MonoidAlgebra L X) := AlgHom.ext fun l ↦ by
      simp [hθ, Algebra.algebraMap_eq_smul_one]
    have h2 : θ.comp (Algebra.TensorProduct.map (.id K _) σ) =
        (MonoidAlgebra.mapAlgHom X σ).comp θ := Algebra.TensorProduct.ext' fun p l ↦ by
      ext x
      simp [hθ]
    have := congrArg (AlgHom.mapValue θ) ((AlgHom.mem_twistedCentralizerBaseChange_iff _).1 hg)
    simpa only [map_mul, AlgHom.mapValue_mapValue, h1, h2] using this

/-- **The rank of a closed diagonalizable subgroup `D(X)` of the `σ`-centralizer** is at most the
number of weights of `D(X)_L → (J_b)_L → G_L` in `L ⊗[K] V`, for every faithful representation `V`
of `G`. -/
theorem finrank_additive_le_ncard_weightSpace_monoidAlgebraBaseChange {V : Type u} [AddCommGroup V]
    [Module K V] [Comodule K H V] (hV : Comodule.IsFaithful (k := K) (H := H) (V := V))
    {X : Type*} [CommGroup X] {φ : twistedCentralizer hσ b →ₐc[K] MonoidAlgebra K X}
    (hφ : Function.Surjective φ) :
    Module.finrank ℤ (Additive X) ≤ {x | DiagonalizableGroup.weightSpace (L ⊗[K] V)
      ((φ.monoidAlgebraBaseChange L).comp (toBaseChangeTwistedCentralizer hσ b).hom).toCoalgHom
        x ≠ ⊥}.ncard :=
  (Comodule.IsFaithful.baseChange (K := L) hV).finrank_additive_le_ncard
    (surjective_monoidAlgebraBaseChange_comp_toBaseChangeTwistedCentralizer hσ hφ)

end TauCeti.CommHopfAlgCat

namespace TauCeti.GeneralLinear

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {b : WithConv (coordinateHopfAlgebra K n →ₐ[K] L)}

/-- **The block scalar matrices in the `σ`-centralizer of a block diagonal matrix.** Let
`b ∈ GL_n(L)` be block diagonal for a partition `p` of the indices into nonempty parts indexed by
`κ`. The block scalar matrices form a split torus `𝔾ₘ^κ → GL_n`: this is the diagonal representation
in which the `i`-th basis vector has as its weight the `p i`-th standard character. The induced
homomorphism `𝔾ₘ^κ → J_b` is a closed immersion. -/
theorem surjective_twistedCentralizerHomOfCommute_of_blockDiagonal {σ : L →ₐ[K] L}
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {κ : Type} {p : Fin n → κ}
    (hp : Function.Surjective p)
    (hb : ∀ i j, p i ≠ p j → (pointToGeneralLinear n b : Matrix (Fin n) (Fin n) L) i j = 0) :
    Function.Surjective (CommHopfAlgCat.twistedCentralizerHomOfCommute hσ
      (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun K (Fin n))
        fun i ↦ Multiplicative.ofAdd (Finsupp.single (p i) (1 : ℤ)))
      (DiagonalizableGroup.commute_diagonalCoordinateMap _ fun i j hij ↦
        hb i j fun h ↦ hij (by rw [h]))) := by
  refine CommHopfAlgCat.twistedCentralizerHomOfCommute_surjective hσ _ _
    (DiagonalizableGroup.surjective_diagonalCoordinateMap _ _ ?_)
  rw [← closure_range_ofAdd_single, ← hp.range_comp, Function.comp_def]

end TauCeti.GeneralLinear
