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
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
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

* Every homomorphism `T → G` of affine groups over `K` whose image commutes with `b` factors through
  a homomorphism `T → J_b`, and this is a closed immersion if `T → G` is one.
* Conversely, a closed diagonalizable subgroup `D(X)` of `J_b` is over `L` a closed subgroup of `G`.
  Its weight spaces in `L ⊗[K] V`, for a representation `V` of `G`, are stable under the
  `σ`-semilinear map `b σ` (`TauCeti.Comodule.semilinearEndOfPoint`).

For `G = GL_n` the first statement applies to a block diagonal matrix `b` and to the torus of block
scalar matrices.

## Main declarations

* `TauCeti.CommHopfAlgCat.twistedCentralizerHomOfCommute`: the homomorphism `T → J_b`, on coordinate
  rings, and `coe_twistedCentralizerPointsMulEquiv_mapDomain_homOfCommute`,
  `twistedCentralizerHomOfCommute_surjective` in the same namespace.
* `TauCeti.CommHopfAlgCat.exists_surjective_of_surjective_twistedCentralizer`: a closed
  diagonalizable subgroup of `J_b` and its weight spaces, and
  `exists_isInternal_finrank_additive_le_ncard`, a bound for its rank.
* `TauCeti.GeneralLinear.exists_surjective_twistedCentralizer_of_blockDiagonal`: a split torus in
  `J_b` for a block diagonal matrix `b`, of rank the number of blocks.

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

section Commute

variable {K H L T : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]
  [CommRing T] [HopfAlgebra K T]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (H →ₐ[K] L)}
  (f : H →ₐc[K] T)
  (hf : Commute (AlgHom.mapValue (Algebra.TensorProduct.includeLeft : T →ₐ[K] T ⊗[K] L)
      (toConv (f : H →ₐ[K] T)))
    (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] T ⊗[K] L) b))

variable (σ) in
include hf in
private theorem mapValue_includeLeft_mapDomain_mem (A : Type u) [CommRing A] [Algebra K A]
    (x : WithConv (T →ₐ[K] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L)
      (BialgHom.mapDomain f x) ∈ AlgHom.twistedCentralizerBaseChange σ A b := by
  have h := hf.map (AlgHom.mapValue (H := H) (Algebra.TensorProduct.map x.ofConv (.id K L)))
  rw [AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id] at h
  rw [AlgHom.mem_twistedCentralizerBaseChange_iff, AlgHom.mapValue_mapValue,
    Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]
  have h1 : BialgHom.mapDomain f x = toConv (x.ofConv.comp (f : H →ₐ[K] T)) := by
    rw [BialgHom.mapDomain_apply]
  rw [h1]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc] using h.eq

variable (σ) in
private noncomputable def pointsHomOfCommute (A : Type u) [CommRing A] [Algebra K A] :
    WithConv (T →ₐ[K] A) →* AlgHom.twistedCentralizerBaseChange σ A b :=
  ((AlgHom.mapValue (H := H) (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L)).comp
    (BialgHom.mapDomain f)).codRestrict _ (mapValue_includeLeft_mapDomain_mem σ f hf A)

private theorem coe_pointsHomOfCommute {A : Type u} [CommRing A] [Algebra K A]
    (x : WithConv (T →ₐ[K] A)) :
    (pointsHomOfCommute σ f hf A x : WithConv (H →ₐ[K] A ⊗[K] L)) =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft (BialgHom.mapDomain f x) := rfl

private theorem coe_pointsHomOfCommute_mapValue {A B : Type u} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (x : WithConv (T →ₐ[K] A)) :
    (pointsHomOfCommute σ f hf B (AlgHom.mapValue φ x) : WithConv (H →ₐ[K] B ⊗[K] L)) =
      AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L)) (pointsHomOfCommute σ f hf A x) := by
  rw [coe_pointsHomOfCommute, coe_pointsHomOfCommute, BialgHom.mapDomain_mapValue_apply,
    AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, Algebra.TensorProduct.map_comp_includeLeft]

private noncomputable def pointsMapOfCommute :
    HopfAlgebra.pointsFunctor (R := K) (H := _root_.CommHopfAlgCat.of K T) ⟶
      AlgHom.twistedCentralizerFunctor.{u, u, u, u} σ b where
  app A := GrpCat.ofHom (pointsHomOfCommute σ f hf A)
  naturality _ _ φ := AlgHom.twistedCentralizerFunctor_naturality _ φ _ _
    (coe_pointsHomOfCommute_mapValue f hf φ.hom)

/-- **Homomorphisms to the `σ`-centralizer.** Let `f` be the coordinate map of a homomorphism
`T → G` of affine groups over `K` whose image commutes with `b ∈ G(L)`. Then `T → G` factors through
the `σ`-centralizer `J_b`, and this is the coordinate map of `T → J_b`. -/
noncomputable def twistedCentralizerHomOfCommute : twistedCentralizer hσ b →ₐc[K] T :=
  (homOfPointsMap (H := _root_.CommHopfAlgCat.of K T)
    (pointsMapOfCommute f hf ≫ (twistedCentralizerPointsIso hσ b).inv)).hom

private theorem twistedCentralizerPointsMulEquiv_mapDomain_homOfCommute {A : Type u} [CommRing A]
    [Algebra K A] (x : WithConv (T →ₐ[K] A)) :
    twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
      (twistedCentralizerHomOfCommute hσ f hf) x) = pointsHomOfCommute σ f hf A x :=
  (twistedCentralizerPointsIso_hom_app_apply hσ b (.of K A) _).symm.trans
    ((twistedCentralizerPointsIso hσ b).hom_app_mapDomain_homOfPointsMap_comp_inv
      (K := _root_.CommHopfAlgCat.of K T) (pointsMapOfCommute f hf) (.of K A) x)

/-- On points, `twistedCentralizerHomOfCommute` sends `x ∈ T(A)` to the image of `f(x) ∈ G(A)` in
`G(A ⊗[K] L)`. -/
theorem coe_twistedCentralizerPointsMulEquiv_mapDomain_homOfCommute {A : Type u} [CommRing A]
    [Algebra K A] (x : WithConv (T →ₐ[K] A)) :
    (twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
      (twistedCentralizerHomOfCommute hσ f hf) x) : WithConv (H →ₐ[K] A ⊗[K] L)) =
    AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L)
      (BialgHom.mapDomain f x) := by
  rw [twistedCentralizerPointsMulEquiv_mapDomain_homOfCommute, coe_pointsHomOfCommute]

private theorem map_twistedCentralizerHomOfCommute_point (h : H) :
    Algebra.TensorProduct.map
        (twistedCentralizerHomOfCommute hσ f hf : twistedCentralizer hσ b →ₐ[K] T) (.id K L)
      ((twistedCentralizerPoint hσ b).ofConv h) = f h ⊗ₜ 1 := by
  have h1 := coe_twistedCentralizerPointsMulEquiv_mapDomain_homOfCommute hσ f hf (toConv (.id K T))
  rw [coe_twistedCentralizerPointsMulEquiv] at h1
  simpa using DFunLike.congr_fun (congrArg ofConv h1) h

private theorem baseChange_twistedCentralizerHomOfCommute (z : L ⊗[K] H) :
    (twistedCentralizerHomOfCommute hσ f hf :
        twistedCentralizer hσ b →ₐ[K] T).toLinearMap.baseChange L
          ((toBaseChangeTwistedCentralizer hσ b).hom z) =
      (f : H →ₐ[K] T).toLinearMap.baseChange L z := by
  have h2 (ψ : twistedCentralizer hσ b →ₐ[K] T) (z : twistedCentralizer hσ b ⊗[K] L) :
      ψ.toLinearMap.baseChange L (Algebra.TensorProduct.comm K _ L z) =
        Algebra.TensorProduct.comm K _ L (Algebra.TensorProduct.map ψ (.id K L) z) := by
    induction z with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul j l => simp
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul l h =>
    rw [toBaseChangeTwistedCentralizer_tmul, map_smul, h2,
      map_twistedCentralizerHomOfCommute_point]
    simp [TensorProduct.smul_tmul']

/-- **Closed subgroups of `G` that commute with `b` are closed subgroups of `J_b`.** -/
theorem twistedCentralizerHomOfCommute_surjective (hsurj : Function.Surjective f) :
    Function.Surjective (twistedCentralizerHomOfCommute hσ f hf) := by
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective K L
    (twistedCentralizerHomOfCommute hσ f hf : twistedCentralizer hσ b →ₐ[K] T).toLinearMap).1
      fun z ↦ ?_
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective L (g := (f : H →ₐ[K] T).toLinearMap) hsurj z
  exact ⟨_, baseChange_twistedCentralizerHomOfCommute hσ f hf y⟩

end Commute

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (H →ₐ[K] L)}

/-- **Closed diagonalizable subgroups of the `σ`-centralizer.** Over `L`, a closed diagonalizable
subgroup `D(X)` of `J_b` is a closed subgroup of `G`. For every representation `V` of `G`, its
weight spaces in `L ⊗[K] V` are stable under the `σ`-semilinear map `b σ`. -/
theorem exists_surjective_of_surjective_twistedCentralizer {X : Type*} [CommGroup X]
    {φ : twistedCentralizer hσ b →ₐc[K] MonoidAlgebra K X} (hφ : Function.Surjective φ) :
    ∃ ν : L ⊗[K] H →ₐc[L] MonoidAlgebra L X, Function.Surjective ν ∧
      ∀ (V : Type u) [AddCommMonoid V] [Module K V] [Comodule K H V] (x : X),
        ∀ v ∈ DiagonalizableGroup.weightSpace (L ⊗[K] V) ν.toCoalgHom x,
          Comodule.semilinearEndOfPoint V σ b v ∈
            DiagonalizableGroup.weightSpace (L ⊗[K] V) ν.toCoalgHom x := by
  obtain ⟨θ, hθ⟩ : ∃ θ : MonoidAlgebra K X ⊗[K] L →ₐ[K] MonoidAlgebra L X,
      ∀ p l, θ (p ⊗ₜ l) = l • MonoidAlgebra.mapAlgHom X (Algebra.ofId K L) p :=
    ⟨Algebra.TensorProduct.productMap (MonoidAlgebra.mapAlgHom X (Algebra.ofId K L))
      (IsScalarTower.toAlgHom K L _), fun p l ↦ by
        rw [Algebra.TensorProduct.productMap_apply_tmul, IsScalarTower.coe_toAlgHom', mul_comm,
          Algebra.smul_def]⟩
  have hg := AlgHom.mapValue_map_mem_twistedCentralizerBaseChange σ (ψ := .id K L) (σ' := σ)
    ((AlgHom.id_comp σ).trans (AlgHom.comp_id σ).symm)
    (φ : twistedCentralizer hσ b →ₐ[K] MonoidAlgebra K X) (twistedCentralizerPoint_mem hσ b)
  rw [AlgHom.mapValue_id, MonoidHom.id_apply] at hg
  set g : WithConv (H →ₐ[K] MonoidAlgebra K X ⊗[K] L) :=
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L)) (twistedCentralizerPoint hσ b)
      with hgdef
  let ν := (φ.monoidAlgebraBaseChange L).comp (toBaseChangeTwistedCentralizer hσ b).hom
  refine ⟨ν, ?_, fun V _ _ _ x v hv ↦ DiagonalizableGroup.semilinearEndOfPoint_mem_weightSpace
    (g := AlgHom.mapValue θ g) ?_ ?_ hv⟩
  · exact (BialgHom.monoidAlgebraBaseChange_surjective L hφ).comp
      (toBaseChangeTwistedCentralizer_surjective hσ b)
  · refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_)
    have key (z : twistedCentralizer hσ b ⊗[K] L) :
        θ (Algebra.TensorProduct.map (φ : twistedCentralizer hσ b →ₐ[K] _) (.id K L) z) =
          φ.monoidAlgebraBaseChange L (Algebra.TensorProduct.comm K _ L z) := by
      induction z with
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul j l =>
        rw [Algebra.TensorProduct.map_tmul, hθ, Algebra.TensorProduct.comm_tmul,
          BialgHom.monoidAlgebraBaseChange_tmul]
        rfl
    have h1 : ν (1 ⊗ₜ h) = φ.monoidAlgebraBaseChange L
        ((toBaseChangeTwistedCentralizer hσ b).hom ((1 : L) ⊗ₜ h)) := rfl
    rw [toBaseChangeTwistedCentralizer_tmul, one_smul, ← key] at h1
    refine Eq.trans ?_ h1.symm
    rw [hgdef]
    simp
  · have h1 : θ.comp Algebra.TensorProduct.includeRight =
        IsScalarTower.toAlgHom K L (MonoidAlgebra L X) := AlgHom.ext fun l ↦ by
      rw [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, hθ, map_one,
        IsScalarTower.coe_toAlgHom', Algebra.algebraMap_eq_smul_one]
    have h2 : θ.comp (Algebra.TensorProduct.map (.id K _) σ) =
        (MonoidAlgebra.mapAlgHom X σ).comp θ := Algebra.TensorProduct.ext' fun p l ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, hθ, hθ]
      ext x
      simp
    have := congrArg (AlgHom.mapValue θ) ((AlgHom.mem_twistedCentralizerBaseChange_iff _).1 hg)
    simpa only [map_mul, AlgHom.mapValue_mapValue, h1, h2] using this

/-- **The rank of a closed diagonalizable subgroup of the `σ`-centralizer** is at most the number of
nonzero summands in some decomposition of `L ⊗[K] V` into subspaces stable under the `σ`-semilinear
map `b σ`, for every faithful finite-dimensional representation `V` of `G`. -/
theorem exists_isInternal_finrank_additive_le_ncard {V : Type u} [AddCommGroup V] [Module K V]
    [Comodule K H V] [Module.Finite K V] (hV : Comodule.IsFaithful (k := K) (H := H) (V := V))
    {X : Type*} [CommGroup X] [DecidableEq X]
    {φ : twistedCentralizer hσ b →ₐc[K] MonoidAlgebra K X} (hφ : Function.Surjective φ) :
    ∃ W : X → Submodule L (L ⊗[K] V), DirectSum.IsInternal W ∧
      (∀ x, ∀ v ∈ W x, Comodule.semilinearEndOfPoint V σ b v ∈ W x) ∧
        Module.finrank ℤ (Additive X) ≤ {x | W x ≠ ⊥}.ncard := by
  obtain rfl := Subsingleton.elim ‹DecidableEq X› (Classical.decEq X)
  obtain ⟨ν, hν, hstable⟩ := exists_surjective_of_surjective_twistedCentralizer hσ hφ
  have hVL : Comodule.IsFaithful (k := L) (H := L ⊗[K] H) (V := L ⊗[K] V) :=
    Comodule.IsFaithful.baseChange (K := L) hV
  have hrank := hVL.finrank_additive_le_ncard hν
  exact ⟨_, DiagonalizableGroup.isInternal_weightSpace (L ⊗[K] V) ν.toCoalgHom, hstable V, hrank⟩

end TauCeti.CommHopfAlgCat

namespace TauCeti.GeneralLinear

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {b : WithConv (coordinateHopfAlgebra K n →ₐ[K] L)}

/-- A matrix commutes with the diagonal torus of weights `wt` if its entries between different
weights vanish. -/
theorem commute_diagonalCoordinateMap {X : Type*} [CommGroup X] {wt : Fin n → X}
    (hb : ∀ i j, wt i ≠ wt j → (pointToGeneralLinear n b : Matrix (Fin n) (Fin n) L) i j = 0) :
    Commute (AlgHom.mapValue (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra K X →ₐ[K] MonoidAlgebra K X ⊗[K] L)
        (toConv (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun K (Fin n)) wt :
          coordinateHopfAlgebra K n →ₐ[K] MonoidAlgebra K X)))
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] MonoidAlgebra K X ⊗[K] L)
        b) := by
  apply (pointsMulEquiv n).injective
  have hD := DiagonalizableGroup.pointToGeneralLinear_comp_diagonalCoordinateMap
    (Pi.basisFun K _) wt
    (toConv (Algebra.TensorProduct.includeLeft : MonoidAlgebra K X →ₐ[K] MonoidAlgebra K X ⊗[K] L))
  rw [map_mul, map_mul, AlgHom.mapValue_apply, pointsMulEquiv_mapValue, pointsMulEquiv_apply,
    pointsMulEquiv_apply]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul]
  refine (congrArg (· * _) hD).trans (Eq.trans ?_ (congrArg (_ * ·) hD).symm)
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.GeneralLinearGroup.map_apply]
  by_cases h : wt i = wt j
  · rw [h, mul_comm]
  · rw [hb i j h, map_zero, mul_zero, zero_mul]

/-- **A split torus in the `σ`-centralizer of a block diagonal matrix.** If `b ∈ GL_n(L)` is block
diagonal for a partition of the indices into nonempty parts indexed by `κ`, then the torus of block
scalar matrices, which is a split torus of rank the cardinality of `κ`, is a closed subgroup of
`J_b`. -/
theorem exists_surjective_twistedCentralizer_of_blockDiagonal {σ : L →ₐ[K] L}
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {κ : Type} {p : Fin n → κ}
    (hp : Function.Surjective p)
    (hb : ∀ i j, p i ≠ p j → (pointToGeneralLinear n b : Matrix (Fin n) (Fin n) L) i j = 0) :
    ∃ f : CommHopfAlgCat.twistedCentralizer hσ b →ₐc[K] MonoidAlgebra K (Multiplicative (κ →₀ ℤ)),
      Function.Surjective f := by
  let wt (i : Fin n) : Multiplicative (κ →₀ ℤ) := .ofAdd (.single (p i) 1)
  have hwt : Subgroup.closure (Set.range wt) = ⊤ := by
    rw [← closure_range_ofAdd_single, ← hp.range_comp]
    rfl
  exact ⟨_, CommHopfAlgCat.twistedCentralizerHomOfCommute_surjective hσ _
    (commute_diagonalCoordinateMap (wt := wt) fun i j hij ↦
      hb i j fun h ↦ hij (by simp only [wt, h]))
      (DiagonalizableGroup.surjective_diagonalCoordinateMap _ _ hwt)⟩

end TauCeti.GeneralLinear
