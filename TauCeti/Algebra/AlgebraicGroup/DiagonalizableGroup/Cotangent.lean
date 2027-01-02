/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CharacterDifferential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.MonoidAlgebra
import TauCeti.GroupTheory.Divisible.Basic

/-!
# The conormal module of a diagonalizable group

For a commutative group `M` and a commutative ring `R`, the diagonalizable group `D(M)` over
`Spec R` has coordinate algebra the group algebra `R[M]`, with counit the coefficient sum. Its
conormal module `ω_{D(M)}`, the augmentation ideal `I` of `R[M]` modulo `I²`, is the base change
`R ⊗[ℤ] M` of the character group: the class of `[g] - 1` corresponds to `1 ⊗ g`. The inverse
is induced by the logarithmic derivative `[g] ↦ 1 ⊗ g`, which satisfies the Leibniz rule for the
action of `R[M]` through the counit and therefore kills `I²`.

For finite `M`, the Cartier dual of `D(M)` is the constant group `M`, and the character
differential of the constant point `g` is the class of `[g] - 1`
(`TauCeti.Bialgebra.characterDifferential_toPoints`). So the linearised Hodge–Tate map
`R ⊗[ℤ] M → ω_{D(M)}` of the constant points of the dual is an isomorphism: for a split group of
multiplicative type, the Hodge–Tate map identifies its character group tensored with `R` with its
module of invariant differentials. For `M = ℤ/p^n` this is the generator `dt/t` of
`ω_{μ_{p^n}} = R ⧸ p^n`. The source is `R ⊗[ℤ] M`, built from the constant points only; the full
group of points of the dual is larger when `Spec R` is disconnected.

## Main declarations

* `TauCeti.DiagonalizableGroup.cotangentSpaceEquiv`: the `R`-linear equivalence
  `R ⊗[ℤ] Additive M ≃ₗ[R] CotangentSpace R R[M]`, sending `r ⊗ g` to `r • [[g] - 1]`.
* `TauCeti.DiagonalizableGroup.cotangentSpaceMap_mapDomainBialgHom_cotangentSpaceEquiv`:
  naturality in the character group.
* `TauCeti.DiagonalizableGroup.tangentLinearEquiv`: the tangent vectors at the identity of the
  diagonalizable group `D(X)` of an additive group `X` are the additive maps on `X`, naturally in
  `X` (`TauCeti.DiagonalizableGroup.tangentLinearEquiv_derivationComp_mapDomainBialgHom`).
* `TauCeti.DiagonalizableGroup.injective_algEquivSelf_apply_single`: if `X` is
  torsion-free, then the tangent vectors of `D(X)` separate its characters, over a nontrivial ring
  with divisible additive group.
* `TauCeti.DiagonalizableGroup.bijective_liftBaseChange_characterDifferential_toPoints`: the
  linearised character differential of the constant points of the dual of `D(M)` is bijective.
* `TauCeti.DiagonalizableGroup.characterDifferentialEquiv`: the resulting Hodge–Tate isomorphism
  `R ⊗[ℤ] Additive M ≃ₗ[R] ω_{D(M)}`, which is `cotangentSpaceEquiv` followed by the double-dual
  identification (`TauCeti.DiagonalizableGroup.characterDifferentialEquiv_eq`).

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  §9.4 (the Hodge–Tate map of a group of multiplicative type).
* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), §9.2.
-/

public section

open Coalgebra TensorProduct TauCeti.Bialgebra

namespace TauCeti.DiagonalizableGroup

variable (R : Type*) [CommRing R] (M : Type*) [CommGroup M]

/-- The logarithmic derivative `R[M] → R ⊗[ℤ] M` at the identity, sending `[g]` to `1 ⊗ g`. -/
private noncomputable def logDerivative : MonoidAlgebra R M →ₗ[R] R ⊗[ℤ] Additive M :=
  (Finsupp.linearCombination R fun g : M ↦ (1 : R) ⊗ₜ[ℤ] Additive.ofMul g) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma logDerivative_single (g : M) (r : R) :
    logDerivative R M (MonoidAlgebra.single g r) = r ⊗ₜ Additive.ofMul g := by
  simp [logDerivative, smul_tmul']

/-- The logarithmic derivative satisfies the Leibniz rule for the action of `R[M]` on
`R ⊗[ℤ] M` through the counit. -/
private lemma logDerivative_mul (a b : MonoidAlgebra R M) :
    logDerivative R M (a * b) =
      counit (R := R) a • logDerivative R M b + counit (R := R) b • logDerivative R M a := by
  induction a using MonoidAlgebra.induction_on with
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
  | smul r a ha =>
    simp only [smul_mul_assoc, map_smul, ha, smul_add, smul_eq_mul, mul_smul,
      smul_comm r (counit (R := R) b)]
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_smul, smul_add]; abel
    | smul r b hb =>
      simp only [mul_smul_comm, map_smul, hb, smul_add, smul_eq_mul, mul_smul, smul_comm r]
    | of h =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
        logDerivative_single, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul,
        ofMul_mul, tmul_add, add_comm]

/-- The inverse of `cotangentSpaceEquiv`: the logarithmic derivative, restricted to the
augmentation ideal, kills products and so descends to the cotangent space. -/
private noncomputable def cotangentSpaceToTensor :
    CotangentSpace R (MonoidAlgebra R M) →ₗ[R] R ⊗[ℤ] Additive M :=
  Ideal.Cotangent.lift
    ((logDerivative R M).comp ((AugmentationIdeal R (MonoidAlgebra R M)).subtype.restrictScalars R))
    fun x y ↦ by
      have hx : counit (R := R) (x : MonoidAlgebra R M) = 0 := by
        simpa using RingHom.mem_ker.1 x.prop
      have hy : counit (R := R) (y : MonoidAlgebra R M) = 0 := by
        simpa using RingHom.mem_ker.1 y.prop
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
        MulMemClass.coe_mul, logDerivative_mul, hx, hy, zero_smul, add_zero]

private lemma cotangentSpaceToTensor_cotangentMap (a : MonoidAlgebra R M) :
    cotangentSpaceToTensor R M (cotangentMap R (MonoidAlgebra R M) a) = logDerivative R M a := by
  rw [cotangentMap_apply, cotangentSpaceToTensor, Ideal.Cotangent.lift_toCotangent]
  simp [MonoidAlgebra.one_def, Algebra.algebraMap_eq_smul_one, logDerivative_single]

/-- **The conormal module of a diagonalizable group.** For a commutative group `M`, the cotangent
space at the identity of the group algebra `R[M]`, the conormal module `ω_{D(M)}` of the
diagonalizable group `D(M)`, is `R ⊗[ℤ] M`: the pure tensor `r ⊗ g` corresponds to the class of
`r • ([g] - 1)`. -/
noncomputable def cotangentSpaceEquiv :
    R ⊗[ℤ] Additive M ≃ₗ[R] CotangentSpace R (MonoidAlgebra R M) :=
  LinearEquiv.ofLinearMap ((monoidAlgebraCotangentHom R M).toIntLinearMap.liftBaseChange R)
    (cotangentSpaceToTensor R M)
    (LinearMap.ext_on_range (span_range_cotangentMap_single_one_eq_top R M) fun g ↦ by
      simp [cotangentSpaceToTensor_cotangentMap, logDerivative_single])
    (by
      ext g
      simp [cotangentSpaceToTensor_cotangentMap, logDerivative_single])

/-- The equivalence sends `r ⊗ g` to `r • [[g] - 1]`. -/
@[simp]
theorem cotangentSpaceEquiv_tmul (r : R) (g : M) :
    cotangentSpaceEquiv R M (r ⊗ₜ Additive.ofMul g) =
      r • cotangentMap R (MonoidAlgebra R M) (.single g 1) := by
  simp [cotangentSpaceEquiv]

/-- The inverse equivalence sends the class of `r • ([g] - 1)` to `r ⊗ g`. This characterizes it,
since these classes span the cotangent space. -/
@[simp]
theorem cotangentSpaceEquiv_symm_cotangentMap_single (g : M) (r : R) :
    (cotangentSpaceEquiv R M).symm (cotangentMap R (MonoidAlgebra R M) (.single g r)) =
      r ⊗ₜ Additive.ofMul g :=
  (cotangentSpaceToTensor_cotangentMap R M _).trans (logDerivative_single R M g r)

/-- **Naturality in the character group.** A homomorphism `f : M →* N` of character groups,
which gives the homomorphism `D(N) → D(M)` of diagonalizable groups, acts on conormal modules by
`r ⊗ g ↦ r ⊗ f g`. -/
theorem cotangentSpaceMap_mapDomainBialgHom_cotangentSpaceEquiv {N : Type*} [CommGroup N]
    (f : M →* N) (x : R ⊗[ℤ] Additive M) :
    cotangentSpaceMap (MonoidAlgebra.mapDomainBialgHom R f) (cotangentSpaceEquiv R M x) =
      cotangentSpaceEquiv R N (f.toAdditive.toIntLinearMap.baseChange R x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r g =>
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
    simp

section Tangent

variable (X : Type*) [AddCommGroup X] (B : Type*) [Ring B] [Algebra R B]

/-- **The tangent space at the identity of a diagonalizable group** `D(X)`, with coefficients in an
algebra `B`, is the group of additive maps `X → B`: a tangent vector `d` corresponds to the map
`x ↦ d x` that differentiates the characters. For a free group `X`,
`TauCeti.SplitTorus.tangentLinearEquiv` describes it by the values on a basis. -/
noncomputable def tangentLinearEquiv :
    Derivation R (MonoidAlgebra R (Multiplicative X))
      (CounitAlgebra R (MonoidAlgebra R (Multiplicative X)) B) ≃ₗ[B] (X →ₗ[ℤ] B) :=
  Derivation.cotangentLinearEquiv.symm ≪≫ₗ
    (cotangentSpaceEquiv R (Multiplicative X)).symm.congrLeft B B ≪≫ₗ
      (LinearMap.liftBaseChangeEquiv R).symm.toAddEquiv.toLinearEquiv
        (fun b c ↦ by ext; simp) ≪≫ₗ
        (AddEquiv.additiveMultiplicative X).toIntLinearEquiv.congrLeft B B

variable {R X B}

/-- The additive map of a tangent vector consists of the derivatives of the characters. -/
@[simp]
theorem tangentLinearEquiv_apply
    (d : Derivation R (MonoidAlgebra R (Multiplicative X))
      (CounitAlgebra R (MonoidAlgebra R (Multiplicative X)) B)) (x : X) :
    tangentLinearEquiv R X B d x =
      CounitAlgebra.algEquivSelf R (MonoidAlgebra R (Multiplicative X)) B
        (d (MonoidAlgebra.single (.ofAdd x) 1)) := by
  obtain ⟨f, rfl⟩ := Derivation.cotangentLinearEquiv.surjective d
  simp [tangentLinearEquiv]

/-- The tangent vector of an additive map `c` differentiates the character `x` to `c x`. -/
-- Apply before the underlying algebra equivalence is unfolded.
@[simp↓]
theorem algEquivSelf_tangentLinearEquiv_symm_single (c : X →ₗ[ℤ] B) (x : X) :
    CounitAlgebra.algEquivSelf R (MonoidAlgebra R (Multiplicative X)) B
      ((tangentLinearEquiv R X B).symm c (MonoidAlgebra.single (.ofAdd x) 1)) = c x := by
  rw [← tangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **The tangent vectors of a torus separate its characters.** The character group `X` has to be
torsion-free, and the additive group of the nontrivial base ring `k` divisible, for example for a
field of characteristic zero. If `k` is a domain, then the weight spaces of a torsion-free
representation are joint eigenspaces of the tangent vectors, by
`TauCeti.DiagonalizableGroup.weightSpace_eq_iInf_eigenspace_differential`. -/
theorem injective_algEquivSelf_apply_single (k : Type*) [CommRing k] [Nontrivial k]
    [IsDivisibleBy k ℤ] (X : Type*) [AddCommGroup X] [Module.IsTorsionFree ℤ X] :
    Function.Injective fun (x : Multiplicative X)
      (d : Derivation k (MonoidAlgebra k (Multiplicative X))
        (CounitAlgebra k (MonoidAlgebra k (Multiplicative X)) k)) ↦
        CounitAlgebra.algEquivSelf k (MonoidAlgebra k (Multiplicative X)) k
          (d (MonoidAlgebra.single x 1)) := fun x y h ↦ by
  by_contra hxy
  have hne : y.toAdd - x.toAdd ≠ 0 := sub_ne_zero.mpr fun h ↦ hxy h.symm
  -- As `k` is divisible, some additive map `c : X → k` takes the value `1` at `y - x`.
  obtain ⟨c, -, hc⟩ := (⊥ : AddSubgroup X).exists_addMonoidHom_eq_zero_and_apply_eq
    (fun n hn h ↦ smul_ne_zero hn hne (AddSubgroup.mem_bot.mp h)) (1 : k)
  have e (z : Multiplicative X) :=
    algEquivSelf_tangentLinearEquiv_symm_single (R := k) c.toIntLinearMap z.toAdd
  have h' := congrFun h ((tangentLinearEquiv k X k).symm c.toIntLinearMap)
  simp only [ofAdd_toAdd, AddMonoidHom.coe_toIntLinearMap] at e h'
  rw [e, e] at h'
  rw [map_sub, h', sub_self] at hc
  exact zero_ne_one hc

/-- **Naturality in the character group.** The differential of the homomorphism `D(Y) → D(X)` given
by `f : X →+ Y` restricts the additive maps on `Y` along `f`. -/
theorem tangentLinearEquiv_derivationComp_mapDomainBialgHom {Y : Type*} [AddCommGroup Y]
    (f : X →+ Y) (d : Derivation R (MonoidAlgebra R (Multiplicative Y))
      (CounitAlgebra R (MonoidAlgebra R (Multiplicative Y)) B)) :
    tangentLinearEquiv R X B
        (derivationComp (MonoidAlgebra.mapDomainBialgHom R f.toMultiplicative) d) =
      tangentLinearEquiv R Y B d ∘ₗ f.toIntLinearMap := by
  ext x
  -- `simp` alone would unfold `CounitAlgebra.algEquivSelf`.
  simp only [tangentLinearEquiv_apply, algEquivSelf_derivationComp_apply, LinearMap.comp_apply,
    AddMonoidHom.coe_toIntLinearMap, BialgHom.coe_toAlgHom, MonoidAlgebra.mapDomainBialgHom_single,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]

end Tangent

section HodgeTate

variable [Finite M]

/-- The linearised character differential of the constant points is `cotangentSpaceEquiv`
followed by the double-dual identification of conormal modules. -/
private lemma liftBaseChange_characterDifferential_toPoints_eq :
    ((characterDifferential R (ConstantGroup.coordinateRing R M)).comp
      (ConstantGroup.toPoints R M).toAdditive).toIntLinearMap.liftBaseChange R =
      (ConvolutionDual.evalBialgEquiv R (MonoidAlgebra R M)).cotangentSpaceEquiv.toLinearMap ∘ₗ
        (cotangentSpaceEquiv R M).toLinearMap := by
  refine AlgebraTensorModule.ext fun r g ↦ ?_
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  simp [characterDifferential_toPoints, -characterDifferential_ofMul]

/-- **The Hodge–Tate map of a split group of multiplicative type is an isomorphism.** For a finite
commutative group `M`, the Cartier dual of the diagonalizable group `D(M)` is the constant group
`M`. The linearised character differential `R ⊗[ℤ] M → ω_{D(M)}` of its constant points,
`r ⊗ g ↦ r • α(g)`, is bijective. -/
theorem bijective_liftBaseChange_characterDifferential_toPoints :
    Function.Bijective (((characterDifferential R (ConstantGroup.coordinateRing R M)).comp
      (ConstantGroup.toPoints R M).toAdditive).toIntLinearMap.liftBaseChange R) := by
  rw [liftBaseChange_characterDifferential_toPoints_eq, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

/-- **The Hodge–Tate isomorphism of a split group of multiplicative type**, `R ⊗[ℤ] M ≅ ω_{D(M)}`
for a finite commutative group `M`: the linearised character differential of the constant points of
the constant group `M`. Its target is the conormal module of the Cartier dual of the constant group,
whose coordinate algebra is the double dual of `R[M]`, the coordinate algebra of `D(M)`. -/
noncomputable def characterDifferentialEquiv :
    R ⊗[ℤ] Additive M ≃ₗ[R]
      CotangentSpace R (ConvolutionDual R (ConstantGroup.coordinateRing R M)) :=
  LinearEquiv.ofBijective _ (bijective_liftBaseChange_characterDifferential_toPoints R M)

/-- The Hodge–Tate isomorphism sends `r ⊗ g` to `r` times the character differential of the
constant point `g`. -/
@[simp]
theorem characterDifferentialEquiv_tmul (r : R) (g : M) :
    characterDifferentialEquiv R M (r ⊗ₜ Additive.ofMul g) =
      r • characterDifferential R (ConstantGroup.coordinateRing R M)
        (Additive.ofMul (ConstantGroup.toPoints R M g)) := by
  simp [characterDifferentialEquiv]

/-- The Hodge–Tate isomorphism is `cotangentSpaceEquiv` followed by the identification of the
conormal module of `R[M]` with that of its double dual. Its inverse and its naturality in `M` are
therefore those of `cotangentSpaceEquiv`. -/
theorem characterDifferentialEquiv_eq :
    characterDifferentialEquiv R M = (cotangentSpaceEquiv R M).trans
      (ConvolutionDual.evalBialgEquiv R (MonoidAlgebra R M)).cotangentSpaceEquiv :=
  LinearEquiv.toLinearMap_injective (liftBaseChange_characterDifferential_toPoints_eq R M)

end HodgeTate

end TauCeti.DiagonalizableGroup
