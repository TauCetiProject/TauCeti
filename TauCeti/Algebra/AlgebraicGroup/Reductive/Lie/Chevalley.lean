/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.Lie.Chevalley.HighestWeight
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.DiagonalRepresentation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Subalgebra
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Tangent
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.Algebra.Lie.Chevalley.Frame.Components
import TauCeti.Algebra.Lie.Chevalley.Matrix
import TauCeti.Algebra.Lie.Chevalley.Reductive

/-!
# The reductive group of the Chevalley Lie algebra

Let `P` be a finite reduced root datum whose character lattice `X` is that of a split torus,
and let `k` be a field of characteristic zero. This file constructs a split reductive group over `k`
whose Lie algebra is the Chevalley Lie algebra `𝔤` of `P` over `k`, and whose roots and Weyl group
with respect to a split maximal torus are those of `P`.

## Outline of the proof

Choose a faithful representation of `𝔤` on `kⁿ` in which the Cartan vectors act by diagonal matrices
whose weights span `X` (`RootPairing.ChevalleyLieAlgebra.exists_injective_matrix`).

* The diagonal representation with these weights is a closed immersion of the torus `T` with
  character lattice `X` into `GLₙ`, and its Lie algebra is the image of the Cartan subalgebra.
* The image of `𝔤` is the Lie algebra of a reductive subgroup `G` of `GLₙ` which contains `T`
  (`TauCeti.HopfIdeal.exists_reductive_quotient_lieEquiv`).
* The Cartan subalgebra is the zero weight space of `T` on `𝔤`, so `T` is a maximal torus of `G`
  (`TauCeti.SplitMaximalTorus.ofAdjointWeightSpaceOneLe`). The other weights are the roots of `P`.
* The Weyl element `exp eᵢ · exp (-fᵢ) · exp eᵢ` of a root is a point of `G`, and it acts on `T` by
  the reflection in the root.

## Main results

* `RootPairing.ChevalleyLieAlgebra.exists_splitMaximalTorus_lieEquiv`: the group, its split maximal
  torus, and the identification of its Lie algebra with the Chevalley Lie algebra.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §7.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §27.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 23.
-/

public section

open CategoryTheory Module TauCeti TensorProduct WithConv
open RootPairing.ChevalleyLieAlgebra

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.ChevalleyLieAlgebra

variable {k : Type u} [Field k] [CharZero k] {r : ℕ} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  [Module.Finite ℤ Y] [Module.Free ℤ Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {c : P.ChevalleyConstants}

local notation "A₀" => k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c
local notation "e[" i "]" => ((1 : k) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀)
local notation "h[" y "]" => ((1 : k) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y : A₀)

variable {n : ℕ} {wt : Fin n → ULift.{u} (Fin r) →₀ ℤ}

omit [CharZero k] in
/-- If every Cartan vector `H_y` acts by the diagonal matrix with entries `⟨x_a, y⟩`, the Cartan
subalgebra acts through the differential of the diagonal representation with weights `x_a`. -/
private theorem tangentLieEquivMatrix_symm_map_cartan {f : A₀ →ₗ⁅k⁆ Matrix (Fin n) (Fin n) k}
    (hf : ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : k)) (t : k ⊗[ℤ] Y) :
    (GeneralLinear.tangentLieEquivMatrix (R := k) (B := k) n).symm (f ((cartan c).baseChange k t)) =
      derivationCompLieHom (B := k)
        (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun k (Fin n))
          fun a ↦ Multiplicative.ofAdd (wt a))
        ((DiagonalizableGroup.tangentLinearEquiv k (ULift.{u} (Fin r) →₀ ℤ) k).symm
          (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t)) := by
  rw [LieEquiv.symm_apply_eq, GeneralLinear.tangentLieEquivMatrix_apply, derivationCompLieHom_apply,
    DiagonalizableGroup.tangentMatrix_derivationComp_diagonalCoordinateMap,
    map_baseChange_cartan hf]
  simp only [LinearMap.IsPerfPair.baseChangeRightEquiv_apply]

omit [Module.Finite ℤ Y] [Module.Free ℤ Y] in
/-- The Weyl element of a root lies in every closed subgroup of `GLₙ` whose Lie algebra contains the
two root vectors, and it acts on the diagonal torus by the reflection in the root. -/
private theorem exists_conjugatesBy_reflection {f : A₀ →ₗ⁅k⁆ Matrix (Fin n) (Fin n) k}
    (hf : ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : k))
    {I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k n)}
    (hI : ∀ i, f e[i] ∈ (I.lieSubalgebra (B := k)).map
      (GeneralLinear.tangentLieEquivMatrix (R := k) (B := k) n).toLieHom) (i : ι) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra k n) I
        (CommAlgCat.of k k),
      (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun k (Fin n))
        fun a ↦ Multiplicative.ofAdd (wt a)).ConjugatesBy g
          (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
            (Equiv.reflection P i)).toMonoidHom := by
  let N := weylUnit (isNilpotent_map_tmul_root f i)
    (isNilpotent_map_tmul_root f (P.reflectionPerm i i))
  have hN : N ∈ GeneralLinear.hopfIdealPointsSubgroup n I k := by
    have hN' : N = nilpotentExpUnit (isNilpotent_map_tmul_root f i) *
        nilpotentExpUnit (isNilpotent_map_tmul_root f (P.reflectionPerm i i)).neg *
          nilpotentExpUnit (isNilpotent_map_tmul_root f i) := Units.ext (by simp [N])
    rw [hN']
    refine mul_mem (mul_mem ?_ ?_) ?_ <;>
      rw [GeneralLinear.nilpotentExpUnit_mem_hopfIdealPointsSubgroup_iff]
    exacts [hI i, neg_mem (hI _), hI i]
  refine ⟨(GeneralLinear.pointsMulEquiv (R := k) (A := k) n).symm N, ?_,
    DiagonalizableGroup.conjugatesBy_diagonalCoordinateMap _ fun a a' h ↦ ?_⟩
  · rwa [← GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff, MulEquiv.apply_symm_apply]
  · rw [MulEquiv.apply_symm_apply] at h
    exact congrArg Multiplicative.ofAdd (reflection_eq_of_weylUnit_apply_ne_zero hf h)

omit [CharZero k] in
/-- The Lie algebra of the diagonal torus with weights `x_a` is contained in the image of the
Chevalley Lie algebra, and it contains the image of the centre. -/
private theorem range_derivationCompLieHom_diagonalCoordinateMap_le
    {j : A₀ →ₗ⁅k⁆ Derivation k (GeneralLinear.coordinateHopfAlgebra k n)
      (Bialgebra.CounitAlgebra k (GeneralLinear.coordinateHopfAlgebra k n) k)}
    {τ : GeneralLinear.coordinateHopfAlgebra k n ⟶ (DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj}
    (hj : ∀ t : k ⊗[ℤ] Y, j ((cartan c).baseChange k t) = derivationCompLieHom (B := k) τ.hom
      ((DiagonalizableGroup.tangentLinearEquiv k (ULift.{u} (Fin r) →₀ ℤ) k).symm
        (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t))) :
    (derivationCompLieHom (B := k) τ.hom).range ≤ j.range ∧
      ∀ z ∈ LieAlgebra.center k A₀, j z ∈ (derivationCompLieHom (B := k) τ.hom).range := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨d, rfl⟩ := (DiagonalizableGroup.tangentLinearEquiv k
      (ULift.{u} (Fin r) →₀ ℤ) k).symm.surjective d
    obtain ⟨t, rfl⟩ := (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap).surjective d
    exact ⟨_, hj t⟩
  · have hz' : z = (cartan c).baseChange k (baseChangeEquiv c k z).1 :=
      (baseChangeEquiv c k).injective <| by
        rw [baseChangeEquiv_cartan]
        exact Prod.ext rfl ((mem_center_baseChange_iff c k z).mp hz).1
    rw [hz', hj]
    exact LieHom.mem_range_self _ _

variable (k c) in
/-- The reductive group, before the torus is known to be maximal. -/
private theorem exists_reductive_lieEquiv :
    ∃ (H : CommHopfAlgCat.{u} k) (_ : Algebra.FiniteType k H)
      (π : H ⟶ (DiagonalizableGroup.coordinateRing k
        (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj)
      (θ : A₀ ≃ₗ⁅k⁆ Dual k (Bialgebra.CotangentSpace k H)),
      reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H) ∧
      (∀ t : k ⊗[ℤ] Y, θ ((cartan c).baseChange k t) =
        BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) π.hom
          (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t)) ∧
      ∃ hπ : Function.Surjective π.hom, ∀ i,
        MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
          (Equiv.reflection P i) ∈
            BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) π.hom hπ := by
  obtain ⟨n, f, wt, hinj, hspan, hf⟩ := exists_injective_matrix c k
  let π₀ : GeneralLinear.coordinateHopfAlgebra k n ⟶ (DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj :=
    CommHopfAlgCat.ofHom (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun k (Fin n))
      fun a ↦ Multiplicative.ofAdd (wt a))
  let j := (GeneralLinear.tangentLieEquivMatrix (R := k) (B := k) n).symm.toLieHom.comp f
  have hj : Function.Injective j :=
    (GeneralLinear.tangentLieEquivMatrix (R := k) (B := k) n).symm.injective.comp hinj
  have hjt (t : k ⊗[ℤ] Y) : j ((cartan c).baseChange k t) = derivationCompLieHom (B := k) π₀.hom
      ((DiagonalizableGroup.tangentLinearEquiv k (ULift.{u} (Fin r) →₀ ℤ) k).symm
        (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t)) :=
    tangentLieEquivMatrix_symm_map_cartan hf t
  have hτ := range_derivationCompLieHom_diagonalCoordinateMap_le hjt
  obtain ⟨I, π, θ, hred, hI, hπ, hθ⟩ :=
    HopfIdeal.exists_reductive_quotient_lieEquiv hj hτ.1 hτ.2
  have hπs : Function.Surjective π.hom := by
    refine Function.Surjective.of_comp (g := (CommHopfAlgCat.mkQuotient _ I).hom) ?_
    rw [← BialgHom.coe_comp, ← CommHopfAlgCat.hom_comp, hπ]
    exact DiagonalizableGroup.surjective_diagonalCoordinateMap _ _
      ((Subgroup.closure_range_ofAdd_comp_eq_top_iff wt).mpr <| by
        rw [← Submodule.span_int_eq_addSubgroupClosure, hspan, Submodule.top_toAddSubgroup])
  refine ⟨_, inferInstance, π, θ.trans (Derivation.cotangentDualLieEquiv (R := k)).symm, hred,
    fun t ↦ ?_, hπs, fun i ↦ (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ _).mpr ?_⟩
  · refine (Derivation.cotangentLinearEquiv (R := k) (B := k)).injective ?_
    rw [BialgHom.cotangentLinearEquiv_tangentVector, LieEquiv.trans_apply,
      Derivation.cotangentDualLieEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    refine derivationCompLieHom_injective_of_surjective (B := k) _
      (CommHopfAlgCat.mkQuotient_surjective _ I) ?_
    refine (hθ _).trans ((hjt t).trans ?_)
    rw [← derivationCompLieHom_apply π.hom, ← LieHom.comp_apply, ← derivationCompLieHom_comp,
      ← CommHopfAlgCat.hom_comp, hπ]
  · obtain ⟨g, hg, hgi⟩ := exists_conjugatesBy_reflection hf (I := I)
      (fun i ↦ hI ▸ ⟨_, LieHom.mem_range_self j e[i], LieEquiv.apply_symm_apply _ _⟩) i
    rw [← SetLike.mem_coe, ← CommHopfAlgCat.range_mapDomain_mkQuotient] at hg
    obtain ⟨g, rfl⟩ := hg
    refine ⟨g, (BialgHom.conjugatesBy_comp_iff (CommHopfAlgCat.mkQuotient_surjective _ I)).mp ?_⟩
    rwa [← CommHopfAlgCat.hom_comp, hπ]

section Weights

variable {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {π : H ⟶ (DiagonalizableGroup.coordinateRing k
    (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj}
  {θ : (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) ≃ₗ⁅k⁆
    Dual k (Bialgebra.CotangentSpace k H)}
  (hθ : ∀ t : k ⊗[ℤ] Y, θ ((cartan c).baseChange k t) =
    BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) π.hom
      (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t))
include hθ

/-- The weight spaces of the torus are the weight spaces of the Cartan vectors. -/
private theorem apply_mem_adjointWeightSpace_iff {x : ULift.{u} (Fin r) →₀ ℤ}
    {v : A₀} :
    θ v ∈ Derivation.adjointWeightSpace π.hom (.ofAdd x) ↔
      ∀ y, ⁅h[y], v⁆ = (P.toLinearMap x y : k) • v := by
  refine (BialgHom.mem_adjointWeightSpace_ofAdd_iff (X := ULift.{u} (Fin r) →₀ ℤ) π.hom).trans ?_
  rw [(LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap).surjective.forall]
  have ht (t : k ⊗[ℤ] Y) : ⁅BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) π.hom
      (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t), θ v⁆ =
        LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t x • θ v ↔
      ⁅(cartan c).baseChange k t, v⁆ = P.toLinearMap.baseChangePairing k (1 ⊗ₜ x) t • v := by
    rw [← hθ, ← LieEquiv.map_lie, ← map_smul,
      LinearMap.IsPerfPair.baseChangeRightEquiv_apply]
    exact θ.injective.eq_iff
  refine (forall_congr' ht).trans ?_
  refine ⟨fun h y ↦ by simpa using h (1 ⊗ₜ y), fun h t ↦ ?_⟩
  induction t with
  | tmul a y =>
    have ha : (a ⊗ₜ[ℤ] cartan c y : A₀) = a • h[y] := by simp [TensorProduct.smul_tmul']
    have hl : ⁅a • h[y], v⁆ = a • ⁅h[y], v⁆ :=
      smul_lie (L := A₀) a _ v
    rw [LinearMap.baseChange_tmul, ha, hl, h, smul_smul]
    simp
  | add s t hs ht => rw [map_add, add_lie, hs, ht, map_add, add_smul]

/-- A vector of trivial weight is tangent to the torus. -/
private theorem adjointWeightSpace_one_le :
    Derivation.adjointWeightSpace π.hom 1 ≤
      LinearMap.range (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) π.hom) := by
  intro w hw
  obtain ⟨v, rfl⟩ : ∃ v, θ v = w := θ.surjective w
  have h := (apply_mem_adjointWeightSpace_iff hθ (x := 0)).mp hw
  have hv : v = (cartan c).baseChange k (baseChangeEquiv c k v).1 := by
    refine (baseChangeEquiv c k).injective ?_
    rw [baseChangeEquiv_cartan]
    refine Prod.ext rfl (Finsupp.ext fun i ↦ ?_)
    have h' := congrArg (fun z ↦ (baseChangeEquiv c k z).2 i) (h (P.coroot i))
    simpa using h'
  rw [hv, hθ]
  exact LinearMap.mem_range_self _ _

/-- The root vector `eᵢ` corresponds to a vector of weight `αᵢ`. -/
private theorem apply_root_mem_adjointWeightSpace (i : ι) :
    θ e[i] ∈ Derivation.adjointWeightSpace π.hom (.ofAdd (P.root i)) :=
  (apply_mem_adjointWeightSpace_iff hθ).mpr fun y ↦ tmul_cartan_lie_tmul_root c y i

/-- The nontrivial weights of the torus are the roots. -/
private theorem nontrivialAdjointWeights_eq :
    Derivation.nontrivialAdjointWeights π.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i) := by
  ext χ
  obtain ⟨x, rfl⟩ : ∃ x : ULift.{u} (Fin r) →₀ ℤ, Multiplicative.ofAdd x = χ :=
    Multiplicative.ofAdd.surjective χ
  refine Derivation.mem_nontrivialAdjointWeights.trans ⟨fun ⟨hx, hbot⟩ ↦ ?_, ?_⟩
  · obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).mp hbot
    obtain ⟨v, rfl⟩ : ∃ v, θ v = w := θ.surjective w
    have h := (apply_mem_adjointWeightSpace_iff hθ).mp hw
    have hinj := (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
    -- The Cartan component of `v` vanishes, since `x` is not trivial.
    have hv : (baseChangeEquiv c k v).1 = 0 := by
      obtain ⟨y, hy⟩ : ∃ y, P.toLinearMap x y ≠ 0 := by
        by_contra! hy
        exact hx (congrArg Multiplicative.ofAdd (hinj (LinearMap.ext fun y ↦ by simp [hy])))
      have h' := congrArg (fun z ↦ (baseChangeEquiv c k z).1) (h y)
      rw [baseChangeEquiv_tmul_cartan_lie_fst, map_smul, Prod.smul_fst, eq_comm] at h'
      exact (smul_eq_zero.mp h').resolve_left (Int.cast_ne_zero.mpr hy)
    -- So some root component does not vanish, and the weight of this component is `x`.
    obtain ⟨i, hi⟩ : ∃ i, (baseChangeEquiv c k v).2 i ≠ 0 := by
      by_contra! hi
      refine hw₀ ?_
      rw [map_eq_zero_iff θ θ.injective, ← map_eq_zero_iff _ (baseChangeEquiv c k).injective]
      exact Prod.ext hv (Finsupp.ext hi)
    refine ⟨i, congrArg Multiplicative.ofAdd (hinj (LinearMap.ext fun y ↦ ?_))⟩
    have h' := congrArg (fun z ↦ (baseChangeEquiv c k z).2 i) (h y)
    simpa [hi] using h'
  · rintro ⟨i, hi⟩
    obtain rfl := Multiplicative.ofAdd.injective hi
    refine ⟨fun h ↦ P.ne_zero i (Multiplicative.ofAdd.injective h), fun h ↦ ?_⟩
    have hi := h.le (apply_root_mem_adjointWeightSpace hθ i)
    exact tmul_root_ne_zero c k i ((map_eq_zero_iff θ θ.injective).mp hi)

end Weights

variable (k c) in
/-- **The Chevalley Lie algebra over a field of characteristic zero is the Lie algebra of a split
reductive group.** Let `P` be a finite reduced root datum whose character lattice is that of a split
torus. There are a reductive group `G` over `k`, a split maximal torus `T` of `G`, and an
isomorphism `θ` from the Chevalley Lie algebra of `P` to `Lie G`, with the following properties.

* `θ` sends the Cartan vector of `t` in `k ⊗ Y` to the tangent vector of `T` that differentiates the
  character `x` to `⟨x, t⟩`.
* `θ` sends the root vector `eᵢ` to the root space of `αᵢ`.
* The roots of `G` with respect to `T` are the roots of `P`.
* Every reflection of `P` is induced by a rational point of `G` normalizing `T`. -/
theorem exists_splitMaximalTorus_lieEquiv :
    ∃ (H : CommHopfAlgCat.{u} k) (_ : Algebra.FiniteType k H) (T : SplitMaximalTorus k H r)
      (θ : A₀ ≃ₗ⁅k⁆ Dual k (Bialgebra.CotangentSpace k H)),
      reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H) ∧
      (∀ t : k ⊗[ℤ] Y, θ ((cartan c).baseChange k t) =
        BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
          (LinearMap.IsPerfPair.baseChangeRightEquiv k P.toLinearMap t)) ∧
      (∀ i, θ e[i] ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) ∧
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
        Set.range (fun i ↦ Multiplicative.ofAdd (P.root i)) ∧
      ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (Equiv.reflection P i) ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  obtain ⟨H, _, π, θ, hH, hθ, hπ, hrefl⟩ := exists_reductive_lieEquiv k c
  refine ⟨H, inferInstance, .ofAdjointWeightSpaceOneLe π hπ (adjointWeightSpace_one_le hθ), θ, hH,
    ?_⟩
  simp only [SplitMaximalTorus.ofAdjointWeightSpaceOneLe_coordinateMap]
  exact ⟨hθ, apply_root_mem_adjointWeightSpace hθ, nontrivialAdjointWeights_eq hθ, hrefl⟩

end RootPairing.ChevalleyLieAlgebra
